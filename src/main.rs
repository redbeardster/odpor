use std::collections::{BTreeMap, HashSet, VecDeque};
use std::env;
use std::fmt;
use std::fs;
use std::process;

use num_bigint::BigInt;

mod formal_loop;

type Pid = usize;
type Var = usize;
type MutexId = usize;
type Reg = usize;
type Val = BigInt;

fn v(n: i64) -> Val {
    Val::from(n)
}
type VectorClock = Vec<usize>;
type BugTrace = (Vec<(Pid, StepAction)>, Vec<Val>, Vec<Vec<Val>>);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MemoryModel {
    SequentialConsistency,
    Tso,
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
enum Op {
    Read {
        var: Var,
        reg: Reg,
    },
    WriteConst {
        var: Var,
        val: Val,
    },
    WriteRegAdd {
        var: Var,
        reg: Reg,
        delta: Val,
    },
    Cas {
        var: Var,
        expected: Val,
        new_val: Val,
        success_reg: Reg,
    },
    Lock {
        mutex: MutexId,
    },
    Unlock {
        mutex: MutexId,
    },
    JumpIfZero {
        reg: Reg,
        target_pc: usize,
    },
    Fence,
}

#[derive(Clone, Debug)]
enum StepAction {
    Instruction(Op),
    FlushBuffer,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Resource {
    Memory(Var),
    Mutex(MutexId),
    Local,
}

impl StepAction {
    fn resource(
        &self,
        num_vars: usize,
        model: MemoryModel,
        buffer_head_var: Option<Var>,
    ) -> (Resource, Option<usize>) {
        match self {
            StepAction::FlushBuffer => {
                let v = buffer_head_var.expect("FlushBuffer called on empty buffer");
                (Resource::Memory(v), Some(v))
            }
            StepAction::Instruction(op) => match op {
                Op::Read { var, .. } => (Resource::Memory(*var), Some(*var)),
                Op::WriteConst { var, .. } | Op::WriteRegAdd { var, .. } => {
                    if model == MemoryModel::Tso {
                        (Resource::Local, None)
                    } else {
                        (Resource::Memory(*var), Some(*var))
                    }
                }
                Op::Cas { var, .. } => (Resource::Memory(*var), Some(*var)),
                Op::Lock { mutex } | Op::Unlock { mutex } => {
                    (Resource::Mutex(*mutex), Some(num_vars + *mutex))
                }
                Op::JumpIfZero { .. } | Op::Fence => (Resource::Local, None),
            },
        }
    }

    fn is_global_write(&self, model: MemoryModel) -> bool {
        match self {
            StepAction::FlushBuffer => true,
            StepAction::Instruction(op) => match op {
                Op::WriteConst { .. } | Op::WriteRegAdd { .. } => {
                    model == MemoryModel::SequentialConsistency
                }
                Op::Cas { .. } | Op::Lock { .. } | Op::Unlock { .. } => true,
                Op::Read { .. } | Op::JumpIfZero { .. } | Op::Fence => false,
            },
        }
    }
}

fn dependent(
    a1: &StepAction,
    a2: &StepAction,
    num_vars: usize,
    model: MemoryModel,
    v1: Option<Var>,
    v2: Option<Var>,
) -> bool {
    let (r1, _) = a1.resource(num_vars, model, v1);
    let (r2, _) = a2.resource(num_vars, model, v2);
    if r1 == Resource::Local || r2 == Resource::Local || r1 != r2 {
        return false;
    }
    a1.is_global_write(model) || a2.is_global_write(model)
}

#[allow(clippy::too_many_arguments)]
fn is_race_conflict(
    a1: &StepAction,
    a2: &StepAction,
    num_vars: usize,
    model: MemoryModel,
    v1: Option<Var>,
    v2: Option<Var>,
    local1: bool,
    local2: bool,
) -> bool {
    if local1 || local2 {
        return false;
    }
    dependent(a1, a2, num_vars, model, v1, v2)
}

struct DotTracer {
    enabled: bool,
    next_id: usize,
    lines: Vec<String>,
}

impl DotTracer {
    fn new(enabled: bool) -> Self {
        Self {
            enabled,
            next_id: 0,
            lines: Vec::new(),
        }
    }

    fn alloc_node(&mut self, label: &str, color: &str) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        if self.enabled {
            self.lines.push(format!(
                "  n{} [label=\"{}\", style=filled, fillcolor=\"{}\", fontname=\"Helvetica\"];",
                id, label, color
            ));
        }
        id
    }

    fn update_node(&mut self, id: usize, label: &str, color: &str) {
        if self.enabled {
            self.lines.push(format!(
                "  n{} [label=\"{}\", style=filled, fillcolor=\"{}\", fontname=\"Helvetica\"];",
                id, label, color
            ));
        }
    }

    fn add_edge(&mut self, from: usize, to: usize, label: &str) {
        if self.enabled {
            self.lines.push(format!(
                "  n{} -> n{} [label=\" {}\", fontname=\"Helvetica\", fontsize=10];",
                from, to, label
            ));
        }
    }

    fn export(&self, filename: &str) -> std::io::Result<()> {
        if self.enabled {
            let content = format!(
                "digraph ODPOR {{\n  rankdir=TB;\n{}\n}}\n",
                self.lines.join("\n")
            );
            fs::write(filename, content)?;
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CheckError {
    IllFormed {
        process: usize,
        pc: usize,
        reason: String,
    },
    Io(String),
    Input(String),
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CheckError::IllFormed {
                process,
                pc,
                reason,
            } => write!(
                f,
                "некорректная программа: поток {process}, шаг {pc}: {reason}"
            ),
            CheckError::Io(reason) => write!(f, "не удалось записать граф поиска: {reason}"),
            CheckError::Input(reason) => write!(f, "{reason}"),
        }
    }
}

#[derive(Default, Clone, Debug)]
struct WakeupTree {
    children: BTreeMap<Pid, WakeupTree>,
    is_leaf: bool,
}

impl WakeupTree {
    fn insert(&mut self, seq: &[Pid]) {
        if self.is_leaf {
            return;
        }
        if let Some((&first, rest)) = seq.split_first() {
            self.children.entry(first).or_default().insert(rest);
        } else {
            self.children.clear();
            self.is_leaf = true;
        }
    }

    fn is_covered(&self, seq: &[Pid]) -> bool {
        if self.is_leaf {
            return true;
        }
        match seq.split_first() {
            None => false,
            Some((&first, rest)) => self
                .children
                .get(&first)
                .is_some_and(|child| child.is_covered(rest)),
        }
    }

    fn remove_sleeping_root(&mut self, sleep: &HashSet<Pid>) {
        self.children.retain(|pid, _| !sleep.contains(pid));
    }
}
#[derive(Clone, Debug)]
struct Event {
    pid: Pid,
    action: StepAction,
    flushed_var: Option<Var>,
    local_access: bool,
    vc: VectorClock,
}

#[derive(Clone)]
enum UndoInfo {
    None,
    PcOnly {
        old_pc: usize,
    },
    Reg {
        old_pc: usize,
        reg: Reg,
        old_val: Val,
    },
    Mem {
        old_pc: usize,
        var: Var,
        old_val: Val,
    },
    BufferPush {
        old_pc: usize,
    },
    BufferPop {
        var: Var,
        val: Val,
    },
    Cas {
        old_pc: usize,
        var: Var,
        old_mem: Val,
        reg: Reg,
        old_reg: Val,
    },
    Mutex {
        old_pc: usize,
        mutex: MutexId,
        old_owner: Option<Pid>,
    },
}

struct SearchResume {
    p: Pid,
    undo: UndoInfo,
    old_proc_vc: VectorClock,
    res_idx: Option<usize>,
    old_write_vc: Option<VectorClock>,
    old_read_vc: Option<VectorClock>,
}

struct SearchFrame {
    node_id: usize,
    sleep: HashSet<Pid>,
    w: WakeupTree,
    enabled: Vec<Pid>,
    processed: HashSet<Pid>,
    pending_races: Vec<(usize, Vec<Pid>)>,
    entered: bool,
    resume: Option<SearchResume>,
}

impl SearchFrame {
    fn new(node_id: usize, sleep: HashSet<Pid>, w: WakeupTree) -> Self {
        Self {
            node_id,
            sleep,
            w,
            enabled: Vec::new(),
            processed: HashSet::new(),
            pending_races: Vec::new(),
            entered: false,
            resume: None,
        }
    }
}

struct ModelChecker<F> {
    program: Vec<Vec<Op>>,
    num_vars: usize,
    num_regs: usize,
    num_mutexes: usize,
    model: MemoryModel,
    max_steps: usize,
    invariant: F,
    tracer: DotTracer,
    explored_traces: usize,
    pruned_by_bound: usize,
    bug_traces: Vec<BugTrace>,
    deadlock_traces: Vec<Vec<(Pid, StepAction)>>,
    finished_obs: Vec<(Vec<Val>, Vec<Vec<Val>>)>,
    explored_paths: Vec<Vec<Pid>>,
    search_log: Option<Vec<String>>,
}

impl<F> ModelChecker<F>
where
    F: Fn(&[Val], &[Vec<Val>]) -> bool,
{
    #[allow(clippy::too_many_arguments)]
    fn new(
        program: Vec<Vec<Op>>,
        num_vars: usize,
        num_regs: usize,
        num_mutexes: usize,
        model: MemoryModel,
        max_steps: usize,
        dot_enabled: bool,
        invariant: F,
    ) -> Self {
        Self {
            program,
            num_vars,
            num_regs,
            num_mutexes,
            model,
            max_steps,
            invariant,
            tracer: DotTracer::new(dot_enabled),
            explored_traces: 0,
            pruned_by_bound: 0,
            bug_traces: Vec::new(),
            deadlock_traces: Vec::new(),
            finished_obs: Vec::new(),
            explored_paths: Vec::new(),
            search_log: None,
        }
    }

    fn note(&mut self, line: String) {
        if let Some(log) = self.search_log.as_mut() {
            log.push(line);
        }
    }

    fn op_well_formed(&self, op: &Op) -> bool {
        match op {
            Op::Read { var, reg }
            | Op::WriteRegAdd { var, reg, .. }
            | Op::Cas {
                var,
                success_reg: reg,
                ..
            } => *var < self.num_vars && *reg < self.num_regs,
            Op::WriteConst { var, .. } => *var < self.num_vars,
            Op::Lock { mutex } | Op::Unlock { mutex } => *mutex < self.num_mutexes,
            Op::JumpIfZero { reg, .. } => *reg < self.num_regs,
            Op::Fence => true,
        }
    }

    fn ill_formed_reason(&self, op: &Op) -> Option<String> {
        match op {
            Op::Read { var, reg } | Op::WriteRegAdd { var, reg, .. } => {
                if *var >= self.num_vars {
                    Some(format!("переменная {var} вне диапазона 0..{}", self.num_vars))
                } else if *reg >= self.num_regs {
                    Some(format!("регистр {reg} вне диапазона 0..{}", self.num_regs))
                } else {
                    None
                }
            }
            Op::WriteConst { var, .. } => (*var >= self.num_vars)
                .then(|| format!("переменная {var} вне диапазона 0..{}", self.num_vars)),
            Op::Cas {
                var, success_reg, ..
            } => {
                if *var >= self.num_vars {
                    Some(format!("переменная {var} вне диапазона 0..{}", self.num_vars))
                } else if *success_reg >= self.num_regs {
                    Some(format!(
                        "регистр {success_reg} вне диапазона 0..{}",
                        self.num_regs
                    ))
                } else {
                    None
                }
            }
            Op::Lock { mutex } | Op::Unlock { mutex } => (*mutex >= self.num_mutexes)
                .then(|| format!("мьютекс {mutex} вне диапазона 0..{}", self.num_mutexes)),
            Op::JumpIfZero { reg, .. } => (*reg >= self.num_regs)
                .then(|| format!("регистр {reg} вне диапазона 0..{}", self.num_regs)),
            Op::Fence => None,
        }
    }

    fn validate_program(&self) -> Result<(), CheckError> {
        for (process, code) in self.program.iter().enumerate() {
            for (pc, op) in code.iter().cloned().enumerate() {
                if let Some(reason) = self.ill_formed_reason(&op) {
                    return Err(CheckError::IllFormed {
                        process,
                        pc,
                        reason,
                    });
                }
            }
        }
        Ok(())
    }

    fn try_run(&mut self, dot_file: Option<&str>) -> Result<(), CheckError> {
        self.validate_program()?;
        let real_procs = self.program.len();
        let total_actors = if self.model == MemoryModel::Tso {
            real_procs * 2
        } else {
            real_procs
        };
        let total_resources = self.num_vars + self.num_mutexes;

        let root_id = self.tracer.alloc_node("Start", "#E3F2FD");

        self.explore(
            root_id,
            &mut Vec::new(),
            &mut vec![0; real_procs],
            &mut vec![v(0); self.num_vars],
            &mut vec![vec![v(0); self.num_regs]; real_procs],
            &mut vec![None; self.num_mutexes],
            &mut vec![VecDeque::new(); real_procs],
            &mut vec![vec![0; total_actors]; total_actors],
            &mut vec![vec![0; total_actors]; total_resources],
            &mut vec![vec![0; total_actors]; total_resources],
            HashSet::new(),
            WakeupTree::default(),
        )?;

        if let Some(path) = dot_file {
            self.tracer
                .export(path)
                .map_err(|err| CheckError::Io(err.to_string()))?;
        }
        Ok(())
    }

    fn actor_action(
        &self,
        actor: Pid,
        pc: &[usize],
        store_buffers: &[VecDeque<(Var, Val)>],
    ) -> Option<(StepAction, Option<Var>)> {
        let real_procs = self.program.len();
        if actor < real_procs {
            self.program[actor]
                .get(pc[actor])
                .map(|op| (StepAction::Instruction(op.clone()), None))
        } else {
            let owner = actor - real_procs;
            store_buffers[owner]
                .front()
                .map(|&(var, _)| (StepAction::FlushBuffer, Some(var)))
        }
    }

    fn get_enabled(
        &self,
        pc: &[usize],
        mutex_owners: &[Option<Pid>],
        store_buffers: &[VecDeque<(Var, Val)>],
    ) -> Vec<Pid> {
        let real_procs = self.program.len();
        let total_actors = if self.model == MemoryModel::Tso {
            real_procs * 2
        } else {
            real_procs
        };

        (0..total_actors)
            .filter(|&actor| {
                if actor < real_procs {
                    if let Some(op) = self.program[actor].get(pc[actor]) {
                        if !self.op_well_formed(op) {
                            false
                        } else {
                            match *op {
                                Op::Lock { mutex } => {
                                    mutex_owners[mutex].is_none() && store_buffers[actor].is_empty()
                                }
                                Op::Unlock { mutex } => mutex_owners[mutex] == Some(actor),
                                Op::Cas { .. } | Op::Fence => store_buffers[actor].is_empty(),
                                _ => true,
                            }
                        }
                    } else {
                        false
                    }
                } else {
                    let owner = actor - real_procs;
                    !store_buffers[owner].is_empty()
                }
            })
            .collect()
    }

    fn update_sleep(
        &self,
        sleep: &HashSet<Pid>,
        executed_action: &StepAction,
        executed_var: Option<Var>,
        executed_local: bool,
        pc: &[usize],
        store_buffers: &[VecDeque<(Var, Val)>],
    ) -> HashSet<Pid> {
        sleep
            .iter()
            .copied()
            .filter(|&q| {
                if let Some((q_action, q_var)) = self.actor_action(q, pc, store_buffers) {
                    let q_local = self.is_local_read(q, &q_action, store_buffers);
                    if q_local || executed_local {
                        true
                    } else {
                        !dependent(
                            &q_action,
                            executed_action,
                            self.num_vars,
                            self.model,
                            q_var,
                            executed_var,
                        )
                    }
                } else {
                    true
                }
            })
            .collect()
    }

    fn merge_vc(target: &mut VectorClock, other: &[usize]) {
        for (t, &o) in target.iter_mut().zip(other.iter()) {
            if o > *t {
                *t = o;
            }
        }
    }

    fn read_mem(
        &self,
        pid: Pid,
        var: Var,
        memory: &[Val],
        store_buffers: &[VecDeque<(Var, Val)>],
    ) -> Val {
        if self.model == MemoryModel::Tso
            && let Some((_, val)) = store_buffers[pid].iter().rev().find(|(v, _)| *v == var)
        {
            return val.clone();
        }
        memory[var].clone()
    }

    fn is_local_read(
        &self,
        actor: Pid,
        action: &StepAction,
        store_buffers: &[VecDeque<(Var, Val)>],
    ) -> bool {
        if self.model != MemoryModel::Tso || actor >= self.program.len() {
            return false;
        }
        match action {
            StepAction::Instruction(Op::Read { var, .. }) => {
                store_buffers[actor].iter().any(|&(v, _)| v == *var)
            }
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_step(
        &self,
        actor: Pid,
        action: &StepAction,
        pc: &mut [usize],
        memory: &mut [Val],
        regs: &mut [Vec<Val>],
        mutex_owners: &mut [Option<Pid>],
        store_buffers: &mut [VecDeque<(Var, Val)>],
    ) -> Result<UndoInfo, CheckError> {
        let real_procs = self.program.len();
        match action {
            StepAction::FlushBuffer => {
                let owner = actor - real_procs;
                let (var, val) = store_buffers[owner].pop_front().unwrap();
                let old_mem = memory[var].clone();
                memory[var] = val;
                Ok(UndoInfo::BufferPop { var, val: old_mem })
            }
            StepAction::Instruction(op) => {
                let old_pc = pc[actor];
                pc[actor] += 1;
                match op {
                    Op::Read { var, reg } => {
                        let old_val = regs[actor][*reg].clone();
                        regs[actor][*reg] = self.read_mem(actor, *var, memory, store_buffers);
                        Ok(UndoInfo::Reg {
                            old_pc,
                            reg: *reg,
                            old_val,
                        })
                    }
                    Op::WriteConst { var, val } => {
                        if self.model == MemoryModel::Tso {
                            store_buffers[actor].push_back((*var, val.clone()));
                            Ok(UndoInfo::BufferPush { old_pc })
                        } else {
                            let old_val = memory[*var].clone();
                            memory[*var] = val.clone();
                            Ok(UndoInfo::Mem {
                                old_pc,
                                var: *var,
                                old_val,
                            })
                        }
                    }
                    Op::WriteRegAdd { var, reg, delta } => {
                        let new_val = &regs[actor][*reg] + delta;
                        if self.model == MemoryModel::Tso {
                            store_buffers[actor].push_back((*var, new_val));
                            Ok(UndoInfo::BufferPush { old_pc })
                        } else {
                            let old_val = memory[*var].clone();
                            memory[*var] = new_val;
                            Ok(UndoInfo::Mem {
                                old_pc,
                                var: *var,
                                old_val,
                            })
                        }
                    }
                    Op::Cas {
                        var,
                        expected,
                        new_val,
                        success_reg,
                    } => {
                        let old_mem = memory[*var].clone();
                        let old_reg = regs[actor][*success_reg].clone();
                        if memory[*var] == *expected {
                            memory[*var] = new_val.clone();
                            regs[actor][*success_reg] = v(1);
                        } else {
                            regs[actor][*success_reg] = v(0);
                        }
                        Ok(UndoInfo::Cas {
                            old_pc,
                            var: *var,
                            old_mem,
                            reg: *success_reg,
                            old_reg,
                        })
                    }
                    Op::Lock { mutex } => {
                        let old_owner = mutex_owners[*mutex];
                        mutex_owners[*mutex] = Some(actor);
                        Ok(UndoInfo::Mutex {
                            old_pc,
                            mutex: *mutex,
                            old_owner,
                        })
                    }
                    Op::Unlock { mutex } => {
                        let old_owner = mutex_owners[*mutex];
                        mutex_owners[*mutex] = None;
                        Ok(UndoInfo::Mutex {
                            old_pc,
                            mutex: *mutex,
                            old_owner,
                        })
                    }
                    Op::JumpIfZero { reg, target_pc } => {
                        if regs[actor][*reg] == v(0) {
                            pc[actor] = *target_pc;
                        }
                        Ok(UndoInfo::PcOnly { old_pc })
                    }
                    Op::Fence => Ok(UndoInfo::None),
                }
            }
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn undo_step(
        &self,
        actor: Pid,
        undo: &UndoInfo,
        pc: &mut [usize],
        memory: &mut [Val],
        regs: &mut [Vec<Val>],
        mutex_owners: &mut [Option<Pid>],
        store_buffers: &mut [VecDeque<(Var, Val)>],
    ) {
        let real_procs = self.program.len();
        match undo {
            UndoInfo::None => pc[actor] -= 1,
            UndoInfo::PcOnly { old_pc } => pc[actor] = *old_pc,
            UndoInfo::Reg {
                old_pc,
                reg,
                old_val,
            } => {
                pc[actor] = *old_pc;
                regs[actor][*reg] = old_val.clone();
            }
            UndoInfo::Mem {
                old_pc,
                var,
                old_val,
            } => {
                pc[actor] = *old_pc;
                memory[*var] = old_val.clone();
            }
            UndoInfo::BufferPush { old_pc } => {
                pc[actor] = *old_pc;
                store_buffers[actor].pop_back();
            }
            UndoInfo::BufferPop { var, val: old_mem } => {
                let owner = actor - real_procs;
                let flushed_val = memory[*var].clone();
                memory[*var] = old_mem.clone();
                store_buffers[owner].push_front((*var, flushed_val));
            }
            UndoInfo::Cas {
                old_pc,
                var,
                old_mem,
                reg,
                old_reg,
            } => {
                pc[actor] = *old_pc;
                memory[*var] = old_mem.clone();
                regs[actor][*reg] = old_reg.clone();
            }
            UndoInfo::Mutex {
                old_pc,
                mutex,
                old_owner,
            } => {
                pc[actor] = *old_pc;
                mutex_owners[*mutex] = *old_owner;
            }
        }
    }
    fn detect_race(
        &self,
        execution: &[Event],
        actor: Pid,
        action: &StepAction,
        flushed_var: Option<Var>,
        current_local: bool,
        proc_vc: &[VectorClock],
    ) -> Vec<(usize, Vec<Pid>)> {
        let mut races = Vec::new();
        let actor_clock = &proc_vc[actor];
        for j in (0..execution.len()).rev() {
            let ev_j = &execution[j];
            if ev_j.pid == actor
                || !is_race_conflict(
                    &ev_j.action,
                    action,
                    self.num_vars,
                    self.model,
                    ev_j.flushed_var,
                    flushed_var,
                    ev_j.local_access,
                    current_local,
                )
            {
                continue;
            }
            let j_time = j + 1;
            let mut is_causal = actor_clock[ev_j.pid] >= j_time;
            if !is_causal {
                for ev_k in &execution[j + 1..] {
                    if is_race_conflict(
                        &ev_j.action,
                        &ev_k.action,
                        self.num_vars,
                        self.model,
                        ev_j.flushed_var,
                        ev_k.flushed_var,
                        ev_j.local_access,
                        ev_k.local_access,
                    ) && ev_k.vc[ev_j.pid] >= j_time
                    {
                        is_causal = true;
                        break;
                    }
                }
            }
            if !is_causal {
                let mut seq = Vec::new();
                for ev_k in &execution[j + 1..] {
                    if ev_k.vc[ev_j.pid] < j_time {
                        seq.push(ev_k.pid);
                    }
                }
                seq.push(actor);
                races.push((j, seq));
            }
        }
        races
    }
    fn restore_clocks(
        p: Pid,
        resume: &SearchResume,
        proc_vc: &mut [VectorClock],
        last_write_vc: &mut [VectorClock],
        last_read_vc: &mut [VectorClock],
    ) {
        proc_vc[p] = resume.old_proc_vc.clone();
        if let Some(res_idx) = resume.res_idx {
            last_write_vc[res_idx] = resume.old_write_vc.clone().unwrap();
            last_read_vc[res_idx] = resume.old_read_vc.clone().unwrap();
        }
    }

    fn absorb_races(
        depth: usize,
        w: &mut WakeupTree,
        pending_races: &mut Vec<(usize, Vec<Pid>)>,
        races: Vec<(usize, Vec<Pid>)>,
    ) {
        for (ancestor_depth, seq) in races {
            if ancestor_depth == depth {
                if !w.is_covered(&seq) {
                    w.insert(&seq);
                }
            } else {
                pending_races.push((ancestor_depth, seq));
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn explore(
        &mut self,
        node_id: usize,
        execution: &mut Vec<Event>,
        pc: &mut Vec<usize>,
        memory: &mut Vec<Val>,
        regs: &mut Vec<Vec<Val>>,
        mutex_owners: &mut Vec<Option<Pid>>,
        store_buffers: &mut Vec<VecDeque<(Var, Val)>>,
        proc_vc: &mut Vec<VectorClock>,
        last_write_vc: &mut Vec<VectorClock>,
        last_read_vc: &mut Vec<VectorClock>,
        sleep: HashSet<Pid>,
        w: WakeupTree,
    ) -> Result<Vec<(usize, Vec<Pid>)>, CheckError> {
        let mut stack = vec![SearchFrame::new(node_id, sleep, w)];
        let mut child_races: Option<Vec<(usize, Vec<Pid>)>> = None;
        let real_procs = self.program.len();

        loop {
            if let Some(races) = child_races.take() {
                let frame = stack.last_mut().expect("child returns to a parent frame");
                let resume = frame.resume.take().expect("parent waits for its child");
                execution.pop();
                self.undo_step(
                    resume.p,
                    &resume.undo,
                    pc,
                    memory,
                    regs,
                    mutex_owners,
                    store_buffers,
                );
                Self::restore_clocks(resume.p, &resume, proc_vc, last_write_vc, last_read_vc);
                self.note(format!("UNDO actor={}", resume.p));
                let depth = execution.len();
                Self::absorb_races(depth, &mut frame.w, &mut frame.pending_races, races);
                frame.sleep.insert(resume.p);
            }

            let frame = stack.last_mut().expect("search stack is not empty");
            if !frame.entered {
                frame.entered = true;
                let depth = execution.len();
                frame.w.remove_sleeping_root(&frame.sleep);
                frame.enabled = self.get_enabled(pc, mutex_owners, store_buffers);
                let enabled_not_sleep: Vec<Pid> = frame
                    .enabled
                    .iter()
                    .copied()
                    .filter(|p| !frame.sleep.contains(p))
                    .collect();
                if frame.enabled.is_empty() {
                    let all_finished = (0..self.program.len()).all(|p| pc[p] == self.program[p].len())
                        && store_buffers.iter().all(|b| b.is_empty());
                    if all_finished {
                        self.explored_traces += 1;
                        self.explored_paths
                            .push(execution.iter().map(|event| event.pid).collect());
                        self.note(format!(
                            "DONE finish path={:?}",
                            execution.iter().map(|event| event.pid).collect::<Vec<_>>()
                        ));
                        let obs = (memory.to_vec(), regs.to_vec());
                        if !self.finished_obs.contains(&obs) {
                            self.finished_obs.push(obs);
                        }
                        if !(self.invariant)(memory, regs) {
                            let trace = execution.iter().map(|e| (e.pid, e.action.clone())).collect();
                            self.bug_traces.push((trace, memory.clone(), regs.clone()));
                            self.tracer.update_node(
                                frame.node_id,
                                &format!("BUG! mem={:?}", memory),
                                "#FFCDD2",
                            );
                        } else {
                            self.tracer.update_node(
                                frame.node_id,
                                &format!("OK mem={:?}", memory),
                                "#C8E6C9",
                            );
                        }
                    } else {
                        let trace = execution.iter().map(|e| (e.pid, e.action.clone())).collect();
                        self.deadlock_traces.push(trace);
                        self.note(format!(
                            "DONE deadlock path={:?}",
                            execution.iter().map(|event| event.pid).collect::<Vec<_>>()
                        ));
                        self.tracer
                            .update_node(frame.node_id, "DEADLOCK!", "#FFCDD2");
                    }
                    let finished = stack.pop().expect("finished frame");
                    if stack.is_empty() {
                        return Ok(finished.pending_races);
                    }
                    child_races = Some(finished.pending_races);
                    continue;
                }
                if depth >= self.max_steps {
                    self.pruned_by_bound += 1;
                    self.note(format!(
                        "DONE prune path={:?}",
                        execution.iter().map(|event| event.pid).collect::<Vec<_>>()
                    ));
                    self.tracer
                        .update_node(frame.node_id, "Bound Exceeded", "#FFF9C4");
                    let finished = stack.pop().expect("pruned frame");
                    if stack.is_empty() {
                        return Ok(finished.pending_races);
                    }
                    child_races = Some(finished.pending_races);
                    continue;
                }
                if enabled_not_sleep.is_empty() {
                    self.note(format!(
                        "DONE sleep path={:?}",
                        execution.iter().map(|event| event.pid).collect::<Vec<_>>()
                    ));
                    self.tracer
                        .update_node(frame.node_id, "Sleep-Pruned", "#ECEFF1");
                    let finished = stack.pop().expect("sleep-pruned frame");
                    if stack.is_empty() {
                        return Ok(finished.pending_races);
                    }
                    child_races = Some(finished.pending_races);
                    continue;
                }
                // A race may insert a sequence into a child that has not been
                // explored yet. That insertion must not drop an enabled process
                // outside the sleep set: the omitted continuation can be the only
                // linearization of its Mazurkiewicz class.
                frame.w.is_leaf = false;
                for &pid in &enabled_not_sleep {
                    frame.w.children.entry(pid).or_default();
                }
                let roots: Vec<Pid> = frame
                    .w
                    .children
                    .keys()
                    .copied()
                    .filter(|pid| frame.enabled.contains(pid) && !frame.sleep.contains(pid))
                    .collect();
                let sleep: Vec<Pid> = {
                    let mut items: Vec<Pid> = frame.sleep.iter().copied().collect();
                    items.sort_unstable();
                    items
                };
                self.note(format!(
                    "ENTER depth={} roots={} sleep={}",
                    depth,
                    roots
                        .iter()
                        .map(usize::to_string)
                        .collect::<Vec<_>>()
                        .join(","),
                    sleep
                        .iter()
                        .map(usize::to_string)
                        .collect::<Vec<_>>()
                        .join(",")
                ));
            }

            let total_actors = if self.model == MemoryModel::Tso {
                self.program.len() * 2
            } else {
                self.program.len()
            };
            let next_p = (0..total_actors).find(|p| {
                frame.w.children.contains_key(p)
                    && !frame.processed.contains(p)
                    && !frame.sleep.contains(p)
                    && frame.enabled.contains(p)
            });
            let Some(p) = next_p else {
                let finished = stack.pop().expect("completed frame");
                if stack.is_empty() {
                    return Ok(finished.pending_races);
                }
                child_races = Some(finished.pending_races);
                continue;
            };

            frame.processed.insert(p);
            self.note(format!("PICK actor={p}"));
            let depth = execution.len();
            let node_id = frame.node_id;
            let (action, flushed_var) = self.actor_action(p, pc, store_buffers).unwrap();
            let local_access = self.is_local_read(p, &action, store_buffers);
            let res_opt = if local_access {
                None
            } else {
                action.resource(self.num_vars, self.model, flushed_var).1
            };
            let races =
                self.detect_race(execution, p, &action, flushed_var, local_access, proc_vc);
            self.note(format!("RACE actor={p} items={}", races.len()));
            Self::absorb_races(depth, &mut frame.w, &mut frame.pending_races, races);
            let new_sleep = self.update_sleep(
                &frame.sleep,
                &action,
                flushed_var,
                local_access,
                pc,
                store_buffers,
            );
            let child_w = frame.w.children.remove(&p).unwrap_or_default();
            let old_proc_vc = proc_vc[p].clone();
            let mut old_write_vc = None;
            let mut old_read_vc = None;
            let mut event_vc = old_proc_vc.clone();
            if let StepAction::FlushBuffer = action {
                let owner = p - real_procs;
                Self::merge_vc(&mut event_vc, &proc_vc[owner]);
            }
            if let Some(res_idx) = res_opt {
                old_write_vc = Some(last_write_vc[res_idx].clone());
                old_read_vc = Some(last_read_vc[res_idx].clone());
                Self::merge_vc(&mut event_vc, &last_write_vc[res_idx]);
                if action.is_global_write(self.model) {
                    Self::merge_vc(&mut event_vc, &last_read_vc[res_idx]);
                }
            }
            event_vc[p] = depth + 1;
            proc_vc[p] = event_vc.clone();
            if let Some(res_idx) = res_opt {
                if action.is_global_write(self.model) {
                    last_write_vc[res_idx] = event_vc.clone();
                    last_read_vc[res_idx].fill(0);
                } else {
                    Self::merge_vc(&mut last_read_vc[res_idx], &event_vc);
                }
            }
            let child_node = self.tracer.alloc_node("...", "#FFFFFF");
            let edge_label = if p < real_procs {
                format!("P{}: {:?}", p + 1, action)
            } else {
                format!(
                    "Flush(P{}, var={})",
                    p - real_procs + 1,
                    flushed_var.unwrap()
                )
            };
            self.tracer.add_edge(node_id, child_node, &edge_label);
            let undo = match self.apply_step(p, &action, pc, memory, regs, mutex_owners, store_buffers)
            {
                Ok(undo) => undo,
                Err(err) => {
                    let resume = SearchResume {
                        p,
                        undo: UndoInfo::PcOnly { old_pc: pc[p] },
                        old_proc_vc,
                        res_idx: res_opt,
                        old_write_vc,
                        old_read_vc,
                    };
                    Self::restore_clocks(p, &resume, proc_vc, last_write_vc, last_read_vc);
                    while let Some(frame) = stack.pop() {
                        if let Some(resume) = frame.resume {
                            execution.pop();
                            self.undo_step(
                                resume.p,
                                &resume.undo,
                                pc,
                                memory,
                                regs,
                                mutex_owners,
                                store_buffers,
                            );
                            Self::restore_clocks(
                                resume.p,
                                &resume,
                                proc_vc,
                                last_write_vc,
                                last_read_vc,
                            );
                        }
                    }
                    return Err(err);
                }
            };
            execution.push(Event {
                pid: p,
                action: action.clone(),
                flushed_var,
                local_access,
                vc: event_vc,
            });
            self.note(format!("STEP actor={p}"));
            frame.resume = Some(SearchResume {
                p,
                undo,
                old_proc_vc,
                res_idx: res_opt,
                old_write_vc,
                old_read_vc,
            });
            stack.push(SearchFrame::new(child_node, new_sleep, child_w));
        }
    }
}
fn spinlock_program() -> Vec<Vec<Op>> {
    let thread = vec![
        Op::Cas {
            var: 0,
            expected: v(0),
            new_val: v(1),
            success_reg: 0,
        },
        Op::JumpIfZero {
            reg: 0,
            target_pc: 0,
        },
        Op::Read { var: 1, reg: 1 },
        Op::WriteRegAdd {
            var: 1,
            reg: 1,
            delta: v(1),
        },
        Op::WriteConst { var: 0, val: v(0) },
    ];
    vec![thread.clone(), thread]
}

fn print_case<F>(
    name: &str,
    program: Vec<Vec<Op>>,
    num_vars: usize,
    num_regs: usize,
    num_mutexes: usize,
    model: MemoryModel,
    max_steps: usize,
    invariant: F,
) where
    F: Fn(&[Val], &[Vec<Val>]) -> bool,
{
    let mut checker = ModelChecker::new(
        program,
        num_vars,
        num_regs,
        num_mutexes,
        model,
        max_steps,
        false,
        invariant,
    );
    if let Err(err) = checker.try_run(None) {
        eprintln!("CASE {name} error={err}");
        process::exit(2);
    }
    println!(
        "CASE {} traces={} bugs={} deadlocks={} pruned={}",
        name,
        checker.explored_traces,
        checker.bug_traces.len(),
        checker.deadlock_traces.len(),
        checker.pruned_by_bound
    );
    for (trace, mem, regs) in &checker.bug_traces {
        println!("BUG {} mem={:?} regs={:?} trace={:?}", name, mem, regs, trace);
    }
    for trace in &checker.deadlock_traces {
        println!("DEADLOCK {} trace={:?}", name, trace);
    }
    let mut obs = checker.finished_obs.clone();
    obs.sort();
    for (mem, regs) in obs {
        println!("OBS {} mem={:?} regs={:?}", name, mem, regs);
    }
}

fn print_outcomes() {
    print_case(
        "racy_increment",
        vec![
            vec![
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: v(1),
                },
            ],
            vec![
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: v(1),
                },
            ],
        ],
        1,
        1,
        0,
        MemoryModel::SequentialConsistency,
        8,
        |mem, _| mem[0] == v(2),
    );
    print_case(
        "mutex_increment",
        vec![
            vec![
                Op::Lock { mutex: 0 },
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: v(1),
                },
                Op::Unlock { mutex: 0 },
            ],
            vec![
                Op::Lock { mutex: 0 },
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: v(1),
                },
                Op::Unlock { mutex: 0 },
            ],
        ],
        1,
        1,
        1,
        MemoryModel::SequentialConsistency,
        16,
        |mem, _| mem[0] == v(2),
    );
    print_case(
        "mutex_deadlock",
        vec![
            vec![
                Op::Lock { mutex: 0 },
                Op::Lock { mutex: 1 },
                Op::Unlock { mutex: 1 },
                Op::Unlock { mutex: 0 },
            ],
            vec![
                Op::Lock { mutex: 1 },
                Op::Lock { mutex: 0 },
                Op::Unlock { mutex: 0 },
                Op::Unlock { mutex: 1 },
            ],
        ],
        0,
        0,
        2,
        MemoryModel::SequentialConsistency,
        16,
        |_, _| true,
    );
    print_case(
        "unlock_requires_owner",
        vec![
            vec![Op::Lock { mutex: 0 }, Op::Unlock { mutex: 0 }],
            vec![Op::Unlock { mutex: 0 }],
        ],
        0,
        0,
        1,
        MemoryModel::SequentialConsistency,
        8,
        |_, _| true,
    );
    print_case(
        "spinlock",
        spinlock_program(),
        2,
        2,
        0,
        MemoryModel::SequentialConsistency,
        20,
        |mem, _| mem[1] == v(2),
    );
    print_case(
        "store_buffering_sc",
        vec![
            vec![
                Op::WriteConst { var: 0, val: v(1) },
                Op::Read { var: 1, reg: 0 },
            ],
            vec![
                Op::WriteConst { var: 1, val: v(1) },
                Op::Read { var: 0, reg: 0 },
            ],
        ],
        2,
        1,
        0,
        MemoryModel::SequentialConsistency,
        8,
        |_mem, regs| !(regs[0][0] == v(0) && regs[1][0] == v(0)),
    );
    print_case(
        "store_buffering_tso",
        vec![
            vec![
                Op::WriteConst { var: 0, val: v(1) },
                Op::Read { var: 1, reg: 0 },
            ],
            vec![
                Op::WriteConst { var: 1, val: v(1) },
                Op::Read { var: 0, reg: 0 },
            ],
        ],
        2,
        1,
        0,
        MemoryModel::Tso,
        20,
        |_mem, regs| !(regs[0][0] == v(0) && regs[1][0] == v(0)),
    );
    print_case(
        "tso_forward",
        vec![vec![
            Op::WriteConst { var: 0, val: v(1) },
            Op::Read { var: 0, reg: 0 },
        ]],
        1,
        1,
        0,
        MemoryModel::Tso,
        8,
        |_mem, regs| regs[0][0] == v(1),
    );
    print_case(
        "tso_message",
        vec![
            vec![
                Op::WriteConst { var: 0, val: v(1) },
                Op::WriteConst { var: 1, val: v(1) },
            ],
            vec![Op::Read { var: 1, reg: 0 }, Op::Read { var: 0, reg: 1 }],
        ],
        2,
        2,
        0,
        MemoryModel::Tso,
        16,
        |_mem, regs| !(regs[1][0] == v(1) && regs[1][1] == v(0)),
    );
    print_case(
        "partial_wakeup",
        vec![
            vec![
                Op::WriteConst { var: 0, val: v(1) },
                Op::Read { var: 0, reg: 0 },
                Op::WriteConst { var: 1, val: v(1) },
            ],
            vec![
                Op::WriteConst { var: 1, val: v(1) },
                Op::Read { var: 1, reg: 0 },
                Op::Read { var: 0, reg: 1 },
            ],
            vec![
                Op::WriteConst { var: 1, val: v(1) },
                Op::WriteConst { var: 0, val: v(1) },
                Op::Read { var: 1, reg: 0 },
            ],
        ],
        2,
        2,
        0,
        MemoryModel::SequentialConsistency,
        16,
        |_, _| true,
    );
}

#[derive(Clone, Debug)]
enum Require {
    Mem { var: Var, value: Val },
    Reg { process: Pid, reg: Reg, value: Val },
}

struct LoadedProgram {
    model: MemoryModel,
    num_vars: usize,
    num_regs: usize,
    num_mutexes: usize,
    max_steps: usize,
    threads: Vec<Vec<Op>>,
    requires: Vec<Require>,
}

fn parse_usize(text: &str, line: usize, what: &str) -> Result<usize, CheckError> {
    text.parse::<usize>().map_err(|_| {
        CheckError::Input(format!("строка {line}: {what} должно быть целым без знака"))
    })
}

fn parse_val(text: &str, line: usize) -> Result<Val, CheckError> {
    text.parse::<Val>()
        .map_err(|_| CheckError::Input(format!("строка {line}: значение должно быть целым")))
}

fn parse_program(text: &str) -> Result<LoadedProgram, CheckError> {
    let mut model = None;
    let mut num_vars = None;
    let mut num_regs = None;
    let mut num_mutexes = None;
    let mut max_steps = None;
    let mut threads: Vec<Vec<Op>> = Vec::new();
    let mut current: Option<Vec<Op>> = None;
    let mut requires = Vec::new();

    for (index, raw) in text.lines().enumerate() {
        let line = index + 1;
        let trimmed = raw.split('#').next().unwrap_or("").trim();
        if trimmed.is_empty() {
            continue;
        }
        let parts: Vec<&str> = trimmed.split_whitespace().collect();
        match parts.as_slice() {
            ["model", "sc"] => model = Some(MemoryModel::SequentialConsistency),
            ["model", "tso"] => model = Some(MemoryModel::Tso),
            ["vars", n] => num_vars = Some(parse_usize(n, line, "vars")?),
            ["regs", n] => num_regs = Some(parse_usize(n, line, "regs")?),
            ["mutexes", n] => num_mutexes = Some(parse_usize(n, line, "mutexes")?),
            ["max_steps", n] => max_steps = Some(parse_usize(n, line, "max_steps")?),
            ["thread"] => {
                if let Some(code) = current.take() {
                    threads.push(code);
                }
                current = Some(Vec::new());
            }
            ["end"] => {
                let Some(code) = current.take() else {
                    return Err(CheckError::Input(format!(
                        "строка {line}: end без открытого thread"
                    )));
                };
                threads.push(code);
            }
            ["require", "mem", var, value] => requires.push(Require::Mem {
                var: parse_usize(var, line, "переменная")?,
                value: parse_val(value, line)?,
            }),
            ["require", "reg", process, reg, value] => requires.push(Require::Reg {
                process: parse_usize(process, line, "поток")?,
                reg: parse_usize(reg, line, "регистр")?,
                value: parse_val(value, line)?,
            }),
            ["read", var, reg] => push_op(
                &mut current,
                line,
                Op::Read {
                    var: parse_usize(var, line, "переменная")?,
                    reg: parse_usize(reg, line, "регистр")?,
                },
            )?,
            ["wc", var, value] => push_op(
                &mut current,
                line,
                Op::WriteConst {
                    var: parse_usize(var, line, "переменная")?,
                    val: parse_val(value, line)?,
                },
            )?,
            ["wra", var, reg, delta] => push_op(
                &mut current,
                line,
                Op::WriteRegAdd {
                    var: parse_usize(var, line, "переменная")?,
                    reg: parse_usize(reg, line, "регистр")?,
                    delta: parse_val(delta, line)?,
                },
            )?,
            ["cas", var, expected, new_val, reg] => push_op(
                &mut current,
                line,
                Op::Cas {
                    var: parse_usize(var, line, "переменная")?,
                    expected: parse_val(expected, line)?,
                    new_val: parse_val(new_val, line)?,
                    success_reg: parse_usize(reg, line, "регистр")?,
                },
            )?,
            ["lock", mutex] => push_op(
                &mut current,
                line,
                Op::Lock {
                    mutex: parse_usize(mutex, line, "мьютекс")?,
                },
            )?,
            ["unlock", mutex] => push_op(
                &mut current,
                line,
                Op::Unlock {
                    mutex: parse_usize(mutex, line, "мьютекс")?,
                },
            )?,
            ["jz", reg, target] => push_op(
                &mut current,
                line,
                Op::JumpIfZero {
                    reg: parse_usize(reg, line, "регистр")?,
                    target_pc: parse_usize(target, line, "адрес перехода")?,
                },
            )?,
            ["fence"] => push_op(&mut current, line, Op::Fence)?,
            _ => {
                return Err(CheckError::Input(format!(
                    "строка {line}: неизвестная команда `{trimmed}`"
                )));
            }
        }
    }
    if let Some(code) = current.take() {
        threads.push(code);
    }
    let loaded = LoadedProgram {
        model: model.ok_or_else(|| CheckError::Input("нет строки model sc|tso".into()))?,
        num_vars: num_vars.ok_or_else(|| CheckError::Input("нет строки vars".into()))?,
        num_regs: num_regs.ok_or_else(|| CheckError::Input("нет строки regs".into()))?,
        num_mutexes: num_mutexes.ok_or_else(|| CheckError::Input("нет строки mutexes".into()))?,
        max_steps: max_steps.ok_or_else(|| CheckError::Input("нет строки max_steps".into()))?,
        threads,
        requires,
    };
    if loaded.threads.is_empty() {
        return Err(CheckError::Input("в программе нет ни одного thread".into()));
    }
    for req in &loaded.requires {
        match req {
            Require::Mem { var, .. } if *var >= loaded.num_vars => {
                return Err(CheckError::Input(format!(
                    "require mem: переменная {var} вне диапазона"
                )));
            }
            Require::Reg { process, reg, .. }
                if *process >= loaded.threads.len() || *reg >= loaded.num_regs =>
            {
                return Err(CheckError::Input(
                    "require reg: поток или регистр вне диапазона".into(),
                ));
            }
            _ => {}
        }
    }
    Ok(loaded)
}

fn push_op(current: &mut Option<Vec<Op>>, line: usize, op: Op) -> Result<(), CheckError> {
    let Some(code) = current.as_mut() else {
        return Err(CheckError::Input(format!(
            "строка {line}: операция вне thread"
        )));
    };
    code.push(op);
    Ok(())
}

fn require_holds(requires: &[Require], mem: &[Val], regs: &[Vec<Val>]) -> bool {
    requires.iter().all(|req| match req {
        Require::Mem { var, value } => mem.get(*var) == Some(value),
        Require::Reg {
            process,
            reg,
            value,
        } => regs.get(*process).and_then(|row| row.get(*reg)) == Some(value),
    })
}

fn check_file(path: &str) -> Result<(), CheckError> {
    let text = fs::read_to_string(path).map_err(|err| {
        CheckError::Input(format!("не удалось прочитать {path}: {err}"))
    })?;
    let loaded = parse_program(&text)?;
    let requires = loaded.requires.clone();
    let mut checker = ModelChecker::new(
        loaded.threads,
        loaded.num_vars,
        loaded.num_regs,
        loaded.num_mutexes,
        loaded.model,
        loaded.max_steps,
        false,
        move |mem, regs| require_holds(&requires, mem, regs),
    );
    checker.try_run(None)?;
    println!(
        "CASE {} traces={} bugs={} deadlocks={} pruned={}",
        path,
        checker.explored_traces,
        checker.bug_traces.len(),
        checker.deadlock_traces.len(),
        checker.pruned_by_bound
    );
    for (trace, mem, regs) in &checker.bug_traces {
        println!("BUG {path} mem={mem:?} regs={regs:?} trace={trace:?}");
    }
    for trace in &checker.deadlock_traces {
        println!("DEADLOCK {path} trace={trace:?}");
    }
    let mut obs = checker.finished_obs.clone();
    obs.sort();
    for (mem, regs) in obs {
        println!("OBS {path} mem={mem:?} regs={regs:?}");
    }
    if !checker.bug_traces.is_empty()
        || !checker.deadlock_traces.is_empty()
        || checker.pruned_by_bound > 0
    {
        process::exit(1);
    }
    Ok(())
}

struct ControlCase {
    name: &'static str,
    program: Vec<Vec<Op>>,
    vars: usize,
    regs: usize,
    mutexes: usize,
    model: MemoryModel,
    fuel: usize,
}

fn control_cases() -> Vec<ControlCase> {
    vec![
        ControlCase {
            name: "racy_increment",
            program: vec![
                vec![
                    Op::Read { var: 0, reg: 0 },
                    Op::WriteRegAdd {
                        var: 0,
                        reg: 0,
                        delta: v(1),
                    },
                ],
                vec![
                    Op::Read { var: 0, reg: 0 },
                    Op::WriteRegAdd {
                        var: 0,
                        reg: 0,
                        delta: v(1),
                    },
                ],
            ],
            vars: 1,
            regs: 1,
            mutexes: 0,
            model: MemoryModel::SequentialConsistency,
            fuel: 8,
        },
        ControlCase {
            name: "mutex_increment",
            program: vec![
                vec![
                    Op::Lock { mutex: 0 },
                    Op::Read { var: 0, reg: 0 },
                    Op::WriteRegAdd {
                        var: 0,
                        reg: 0,
                        delta: v(1),
                    },
                    Op::Unlock { mutex: 0 },
                ],
                vec![
                    Op::Lock { mutex: 0 },
                    Op::Read { var: 0, reg: 0 },
                    Op::WriteRegAdd {
                        var: 0,
                        reg: 0,
                        delta: v(1),
                    },
                    Op::Unlock { mutex: 0 },
                ],
            ],
            vars: 1,
            regs: 1,
            mutexes: 1,
            model: MemoryModel::SequentialConsistency,
            fuel: 16,
        },
        ControlCase {
            name: "mutex_deadlock",
            program: vec![
                vec![
                    Op::Lock { mutex: 0 },
                    Op::Lock { mutex: 1 },
                    Op::Unlock { mutex: 1 },
                    Op::Unlock { mutex: 0 },
                ],
                vec![
                    Op::Lock { mutex: 1 },
                    Op::Lock { mutex: 0 },
                    Op::Unlock { mutex: 0 },
                    Op::Unlock { mutex: 1 },
                ],
            ],
            vars: 0,
            regs: 0,
            mutexes: 2,
            model: MemoryModel::SequentialConsistency,
            fuel: 16,
        },
        ControlCase {
            name: "unlock_requires_owner",
            program: vec![
                vec![Op::Lock { mutex: 0 }, Op::Unlock { mutex: 0 }],
                vec![Op::Unlock { mutex: 0 }],
            ],
            vars: 0,
            regs: 0,
            mutexes: 1,
            model: MemoryModel::SequentialConsistency,
            fuel: 8,
        },
        ControlCase {
            name: "spinlock",
            program: spinlock_program(),
            vars: 2,
            regs: 2,
            mutexes: 0,
            model: MemoryModel::SequentialConsistency,
            fuel: 20,
        },
        ControlCase {
            name: "store_buffering_sc",
            program: vec![
                vec![
                    Op::WriteConst { var: 0, val: v(1) },
                    Op::Read { var: 1, reg: 0 },
                ],
                vec![
                    Op::WriteConst { var: 1, val: v(1) },
                    Op::Read { var: 0, reg: 0 },
                ],
            ],
            vars: 2,
            regs: 1,
            mutexes: 0,
            model: MemoryModel::SequentialConsistency,
            fuel: 8,
        },
        ControlCase {
            name: "store_buffering_tso",
            program: vec![
                vec![
                    Op::WriteConst { var: 0, val: v(1) },
                    Op::Read { var: 1, reg: 0 },
                ],
                vec![
                    Op::WriteConst { var: 1, val: v(1) },
                    Op::Read { var: 0, reg: 0 },
                ],
            ],
            vars: 2,
            regs: 1,
            mutexes: 0,
            model: MemoryModel::Tso,
            fuel: 20,
        },
        ControlCase {
            name: "tso_forward",
            program: vec![vec![
                Op::WriteConst { var: 0, val: v(1) },
                Op::Read { var: 0, reg: 0 },
            ]],
            vars: 1,
            regs: 1,
            mutexes: 0,
            model: MemoryModel::Tso,
            fuel: 8,
        },
        ControlCase {
            name: "tso_message",
            program: vec![
                vec![
                    Op::WriteConst { var: 0, val: v(1) },
                    Op::WriteConst { var: 1, val: v(1) },
                ],
                vec![Op::Read { var: 1, reg: 0 }, Op::Read { var: 0, reg: 1 }],
            ],
            vars: 2,
            regs: 2,
            mutexes: 0,
            model: MemoryModel::Tso,
            fuel: 16,
        },
        ControlCase {
            name: "partial_wakeup",
            program: vec![
                vec![
                    Op::WriteConst { var: 0, val: v(1) },
                    Op::Read { var: 0, reg: 0 },
                    Op::WriteConst { var: 1, val: v(1) },
                ],
                vec![
                    Op::WriteConst { var: 1, val: v(1) },
                    Op::Read { var: 1, reg: 0 },
                    Op::Read { var: 0, reg: 1 },
                ],
                vec![
                    Op::WriteConst { var: 1, val: v(1) },
                    Op::WriteConst { var: 0, val: v(1) },
                    Op::Read { var: 1, reg: 0 },
                ],
            ],
            vars: 2,
            regs: 2,
            mutexes: 0,
            model: MemoryModel::SequentialConsistency,
            fuel: 16,
        },
    ]
}

fn run_checker_case(case: &ControlCase, log: bool) -> ModelChecker<fn(&[Val], &[Vec<Val>]) -> bool> {
    let mut checker = ModelChecker::new(
        case.program.clone(),
        case.vars,
        case.regs,
        case.mutexes,
        case.model,
        case.fuel,
        false,
        (|_, _| true) as fn(&[Val], &[Vec<Val>]) -> bool,
    );
    if log {
        checker.search_log = Some(Vec::new());
    }
    checker.try_run(None).expect("control case");
    checker
}

fn formal_program(case: &ControlCase) -> formal_loop::Program {
    formal_loop::Program {
        model: case.model,
        code: case.program.clone(),
        vars: case.vars,
        regs: case.regs,
        mutexes: case.mutexes,
        fuel: case.fuel,
    }
}

fn refine(compare_traces: bool) -> i32 {
    let rustc = std::process::Command::new("rustc")
        .arg("--version")
        .output()
        .ok()
        .and_then(|output| String::from_utf8(output.stdout).ok())
        .unwrap_or_else(|| "rustc unavailable".into());
    println!("BINARY {}", rustc.trim());
    let mut failed = false;
    for case in control_cases() {
        let checker = run_checker_case(&case, true);
        let formal = formal_loop::run(&formal_program(&case), true);
        let mut checker_obs: Vec<_> = checker.finished_obs.clone();
        checker_obs.sort();
        checker_obs.dedup();
        let formal_obs: Vec<_> = formal.observations.iter().cloned().collect();
        let obs_ok = checker_obs == formal_obs;
        let dead_ok = checker.deadlock_traces.len() == formal.deadlocks;
        let prune_ok = checker.pruned_by_bound == formal.pruned;
        let checker_traces: std::collections::BTreeSet<Vec<Pid>> =
            checker.explored_paths.iter().cloned().collect();
        let traces_ok = !compare_traces || checker_traces == formal.traces;
        if obs_ok && dead_ok && prune_ok && traces_ok {
            println!(
                "REFINE {} observations={} deadlocks={} pruned={} traces={}",
                case.name,
                checker_obs.len(),
                formal.deadlocks,
                formal.pruned,
                checker.explored_traces
            );
        } else {
            failed = true;
            println!(
                "DIFF {} observations={} formal_observations={} deadlocks={} formal_deadlocks={} pruned={} formal_pruned={} traces={} formal_traces={}",
                case.name,
                checker_obs.len(),
                formal_obs.len(),
                checker.deadlock_traces.len(),
                formal.deadlocks,
                checker.pruned_by_bound,
                formal.pruned,
                checker_traces.len(),
                formal.traces.len()
            );
        }
        let checker_log = checker.search_log.clone().unwrap_or_default();
        if let Some((index, left, right)) = checker_log
            .iter()
            .zip(formal.log.iter())
            .enumerate()
            .find(|(_, (left, right))| left != right)
            .map(|(index, (left, right))| (index, left.clone(), right.clone()))
        {
            println!(
                "DIVERGE {} step={} checker={} formal={}",
                case.name, index, left, right
            );
        } else if checker_log.len() != formal.log.len() {
            println!(
                "DIVERGE {} step={} checker_len={} formal_len={}",
                case.name,
                checker_log.len().min(formal.log.len()),
                checker_log.len(),
                formal.log.len()
            );
        } else {
            println!("LOG {} steps={}", case.name, checker_log.len());
        }
    }
    if failed { 1 } else { 0 }
}

fn print_usage() {
    eprintln!("использование: opdr [--outcomes | --refine | --refine-traces | --help | check ФАЙЛ]");
}

fn main() {
    let mut args = env::args().skip(1);
    match args.next().as_deref() {
        None => {}
        Some("--outcomes") if args.next().is_none() => {
            print_outcomes();
            return;
        }
        Some("--refine") if args.next().is_none() => {
            process::exit(refine(false));
        }
        Some("--refine-traces") if args.next().is_none() => {
            process::exit(refine(true));
        }
        Some("--help") if args.next().is_none() => {
            print_usage();
            return;
        }
        Some("check") => {
            let Some(path) = args.next() else {
                eprintln!("команде check нужен файл программы");
                print_usage();
                process::exit(2);
            };
            if args.next().is_some() {
                eprintln!("лишний аргумент после файла программы");
                process::exit(2);
            }
            if let Err(err) = check_file(&path) {
                eprintln!("{err}");
                process::exit(2);
            }
            return;
        }
        Some(other) => {
            eprintln!("неизвестный аргумент: {other}");
            print_usage();
            process::exit(2);
        }
    }
    println!("=== ТЕСТ 1: Lock-Free Spinlock на CAS (Sequential Consistency) ===");
    let spinlock_thread = vec![
        Op::Cas {
            var: 0,
            expected: v(0),
            new_val: v(1),
            success_reg: 0,
        },
        Op::JumpIfZero {
            reg: 0,
            target_pc: 0,
        },
        Op::Read { var: 1, reg: 1 },
        Op::WriteRegAdd {
            var: 1,
            reg: 1,
            delta: v(1),
        },
        Op::WriteConst { var: 0, val: v(0) },
    ];
    let mut checker_cas = ModelChecker::new(
        vec![spinlock_thread.clone(), spinlock_thread],
        2,
        2,
        0,
        MemoryModel::SequentialConsistency,
        14,
        true,
        |mem, _| mem[1] == v(2),
    );
    if let Err(err) = checker_cas.try_run(Some("odpor_cas_tree.dot")) {
        eprintln!("{err}");
        process::exit(2);
    }
    println!(
        "Завершённых трасс: {}, Отсечено по лимиту цикла: {}, Багов инварианта: {}",
        checker_cas.explored_traces,
        checker_cas.pruned_by_bound,
        checker_cas.bug_traces.len()
    );
    println!("Граф дерева поиска сохранён в: odpor_cas_tree.dot\n");
    println!("=== ТЕСТ 2: Тест Store Buffering на слабой памяти x86-TSO ===");
    let sb_program = vec![
        vec![
            Op::WriteConst { var: 0, val: v(1) },
            Op::Read { var: 1, reg: 0 },
        ],
        vec![
            Op::WriteConst { var: 1, val: v(1) },
            Op::Read { var: 0, reg: 0 },
        ],
    ];
    let mut checker_tso = ModelChecker::new(
        sb_program,
        2,
        1,
        0,
        MemoryModel::Tso,
        20,
        false,
        |_mem, regs| !(regs[0][0] == v(0) && regs[1][0] == v(0)),
    );
    if let Err(err) = checker_tso.try_run(None) {
        eprintln!("{err}");
        process::exit(2);
    }
    println!(
        "Проверено TSO-трасс: {}, Поймано нарушений SC (оба r0 == 0): {}",
        checker_tso.explored_traces,
        checker_tso.bug_traces.len()
    );
    if let Some((trace, _, regs)) = checker_tso.bug_traces.first() {
        println!(
            "\nПример TSO-аномалии (P1.r0 = {}, P2.r0 = {}):",
            regs[0][0], regs[1][0]
        );
        for (actor, act) in trace {
            if *actor < 2 {
                println!("  Поток {}: {:?}", actor + 1, act);
            } else {
                println!("  Память: FlushBuffer(Поток {})", actor - 2 + 1);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spinlock_thread() -> Vec<Op> {
        vec![
            Op::Cas {
                var: 0,
                expected: v(0),
                new_val: v(1),
                success_reg: 0,
            },
            Op::JumpIfZero {
                reg: 0,
                target_pc: 0,
            },
            Op::Read { var: 1, reg: 1 },
            Op::WriteRegAdd {
                var: 1,
                reg: 1,
                delta: v(1),
            },
            Op::WriteConst { var: 0, val: v(0) },
        ]
    }

    fn run_checker<F>(
        program: Vec<Vec<Op>>,
        num_vars: usize,
        num_regs: usize,
        num_mutexes: usize,
        model: MemoryModel,
        max_steps: usize,
        invariant: F,
    ) -> ModelChecker<F>
    where
        F: Fn(&[Val], &[Vec<Val>]) -> bool,
    {
        let mut checker = ModelChecker::new(
            program,
            num_vars,
            num_regs,
            num_mutexes,
            model,
            max_steps,
            false,
            invariant,
        );
        checker
            .try_run(None)
            .expect("контрольная программа должна быть корректной");
        checker
    }

    #[test]
    fn mutex_increment_preserves_counter() {
        let program = vec![
            vec![
                Op::Lock { mutex: 0 },
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: v(1),
                },
                Op::Unlock { mutex: 0 },
            ],
            vec![
                Op::Lock { mutex: 0 },
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: v(1),
                },
                Op::Unlock { mutex: 0 },
            ],
        ];
        let checker = run_checker(
            program,
            1,
            1,
            1,
            MemoryModel::SequentialConsistency,
            16,
            |mem, _| mem[0] == v(2),
        );
        assert!(checker.explored_traces > 0);
        assert!(checker.bug_traces.is_empty());
        assert!(checker.deadlock_traces.is_empty());
    }

    #[test]
    fn finds_mutex_deadlock() {
        let program = vec![
            vec![
                Op::Lock { mutex: 0 },
                Op::Lock { mutex: 1 },
                Op::Unlock { mutex: 1 },
                Op::Unlock { mutex: 0 },
            ],
            vec![
                Op::Lock { mutex: 1 },
                Op::Lock { mutex: 0 },
                Op::Unlock { mutex: 0 },
                Op::Unlock { mutex: 1 },
            ],
        ];
        let checker = run_checker(
            program,
            0,
            0,
            2,
            MemoryModel::SequentialConsistency,
            16,
            |_, _| true,
        );
        assert!(!checker.deadlock_traces.is_empty());
    }

    #[test]
    fn unlock_requires_owner() {
        // Thread 1 starts with Unlock of a mutex it does not own. Only the
        // owner may release the mutex, so thread 1 stays blocked and the
        // finished run of thread 0 leaves a deadlock.
        let program = vec![
            vec![Op::Lock { mutex: 0 }, Op::Unlock { mutex: 0 }],
            vec![Op::Unlock { mutex: 0 }],
        ];
        let checker = run_checker(
            program,
            0,
            0,
            1,
            MemoryModel::SequentialConsistency,
            8,
            |_, _| true,
        );
        assert_eq!(checker.explored_traces, 0);
        assert!(!checker.deadlock_traces.is_empty());
    }

    #[test]
    fn finds_racy_increment_bug() {
        let program = vec![
            vec![
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: v(1),
                },
            ],
            vec![
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: v(1),
                },
            ],
        ];
        let checker = run_checker(
            program,
            1,
            1,
            0,
            MemoryModel::SequentialConsistency,
            8,
            |mem, _| mem[0] == v(2),
        );
        assert!(!checker.bug_traces.is_empty());
    }

    #[test]
    fn spinlock_preserves_counter() {
        let checker = run_checker(
            vec![spinlock_thread(), spinlock_thread()],
            2,
            2,
            0,
            MemoryModel::SequentialConsistency,
            20,
            |mem, _| mem[1] == v(2),
        );
        assert!(checker.explored_traces >= 2);
        assert!(checker.bug_traces.is_empty());
    }

    #[test]
    fn spinlock_explores_second_thread_entering_first() {
        let program = vec![
            vec![
                Op::Cas {
                    var: 0,
                    expected: v(0),
                    new_val: v(1),
                    success_reg: 0,
                },
                Op::JumpIfZero {
                    reg: 0,
                    target_pc: 0,
                },
                Op::WriteConst { var: 1, val: v(1) },
                Op::WriteConst { var: 0, val: v(0) },
            ],
            vec![
                Op::Cas {
                    var: 0,
                    expected: v(0),
                    new_val: v(1),
                    success_reg: 0,
                },
                Op::JumpIfZero {
                    reg: 0,
                    target_pc: 0,
                },
                Op::Read { var: 1, reg: 1 },
                Op::WriteConst { var: 0, val: v(0) },
            ],
        ];
        let checker = run_checker(
            program,
            2,
            2,
            0,
            MemoryModel::SequentialConsistency,
            20,
            |_, regs| regs[1][1] == v(1),
        );
        assert!(
            !checker.bug_traces.is_empty(),
            "must observe the schedule where thread 2 enters the critical section first"
        );
    }

    #[test]
    fn partial_wakeup_keeps_uncovered_continuation() {
        // Sleep-set search explores 99 traces of this program. Before the
        // missing roots were restored, a length-two reversal left a partial
        // child that skipped process 2 and lost the singleton class
        // [2, 2, 2, 1, 1, 1, 0, 0, 0].
        let program = vec![
            vec![
                Op::WriteConst { var: 0, val: v(1) },
                Op::Read { var: 0, reg: 0 },
                Op::WriteConst { var: 1, val: v(1) },
            ],
            vec![
                Op::WriteConst { var: 1, val: v(1) },
                Op::Read { var: 1, reg: 0 },
                Op::Read { var: 0, reg: 1 },
            ],
            vec![
                Op::WriteConst { var: 1, val: v(1) },
                Op::WriteConst { var: 0, val: v(1) },
                Op::Read { var: 1, reg: 0 },
            ],
        ];
        let checker = run_checker(
            program,
            2,
            2,
            0,
            MemoryModel::SequentialConsistency,
            16,
            |_, _| true,
        );
        assert!(checker.deadlock_traces.is_empty());
        assert!(checker.bug_traces.is_empty());
        assert!(
            checker.finished_obs.iter().any(|(mem, regs)| {
                mem == &vec![v(1), v(1)] && regs[1][1] == v(1)
            }),
            "the continuation that reads var 0 after process 2 must stay covered"
        );
        assert!(
            checker.finished_obs.iter().any(|(mem, regs)| {
                mem == &vec![v(1), v(1)] && regs[1][1] == v(0)
            }),
            "the other finished observation must stay covered"
        );
    }

    #[test]
    fn sc_store_buffering_forbids_both_zero() {
        let program = vec![
            vec![
                Op::WriteConst { var: 0, val: v(1) },
                Op::Read { var: 1, reg: 0 },
            ],
            vec![
                Op::WriteConst { var: 1, val: v(1) },
                Op::Read { var: 0, reg: 0 },
            ],
        ];
        let checker = run_checker(
            program,
            2,
            1,
            0,
            MemoryModel::SequentialConsistency,
            8,
            |_mem, regs| !(regs[0][0] == v(0) && regs[1][0] == v(0)),
        );
        assert!(checker.explored_traces > 0);
        assert!(checker.bug_traces.is_empty());
    }

    #[test]
    fn tso_store_buffering_finds_both_zero() {
        let program = vec![
            vec![
                Op::WriteConst { var: 0, val: v(1) },
                Op::Read { var: 1, reg: 0 },
            ],
            vec![
                Op::WriteConst { var: 1, val: v(1) },
                Op::Read { var: 0, reg: 0 },
            ],
        ];
        let checker = run_checker(program, 2, 1, 0, MemoryModel::Tso, 20, |_mem, regs| {
            !(regs[0][0] == v(0) && regs[1][0] == v(0))
        });
        assert!(!checker.bug_traces.is_empty());
    }

    #[test]
    fn tso_forwards_own_store_to_later_load() {
        let program = vec![vec![
            Op::WriteConst { var: 0, val: v(1) },
            Op::Read { var: 0, reg: 0 },
        ]];
        let checker = run_checker(program, 1, 1, 0, MemoryModel::Tso, 8, |_mem, regs| {
            regs[0][0] == v(1)
        });
        assert!(checker.explored_traces > 0);
        assert!(checker.bug_traces.is_empty());
    }

    #[test]
    fn tso_preserves_message_passing() {
        let program = vec![
            vec![
                Op::WriteConst { var: 0, val: v(1) },
                Op::WriteConst { var: 1, val: v(1) },
            ],
            vec![Op::Read { var: 1, reg: 0 }, Op::Read { var: 0, reg: 1 }],
        ];
        let checker = run_checker(program, 2, 2, 0, MemoryModel::Tso, 16, |_mem, regs| {
            !(regs[1][0] == v(1) && regs[1][1] == v(0))
        });
        assert!(checker.explored_traces > 0);
        assert!(checker.bug_traces.is_empty());
    }

    fn try_checker(
        program: Vec<Vec<Op>>,
        num_vars: usize,
        num_regs: usize,
        num_mutexes: usize,
        model: MemoryModel,
        max_steps: usize,
    ) -> Result<ModelChecker<impl Fn(&[Val], &[Vec<Val>]) -> bool>, CheckError> {
        let mut checker = ModelChecker::new(
            program,
            num_vars,
            num_regs,
            num_mutexes,
            model,
            max_steps,
            false,
            |_, _| true,
        );
        checker.try_run(None)?;
        Ok(checker)
    }

    #[test]
    fn rejects_out_of_range_variable() {
        let err = try_checker(
            vec![vec![Op::Read { var: 5, reg: 0 }]],
            1,
            1,
            0,
            MemoryModel::SequentialConsistency,
            6,
        )
        .err()
        .expect("out-of-range variable must be rejected");
        assert!(matches!(err, CheckError::IllFormed { process: 0, pc: 0, .. }));
    }

    #[test]
    fn rejects_out_of_range_register_and_mutex() {
        let reg_err = try_checker(
            vec![vec![Op::Read { var: 0, reg: 7 }]],
            1,
            1,
            0,
            MemoryModel::SequentialConsistency,
            6,
        )
        .err()
        .expect("out-of-range register must be rejected");
        assert!(matches!(reg_err, CheckError::IllFormed { .. }));
        let mutex_err = try_checker(
            vec![vec![Op::Lock { mutex: 3 }]],
            0,
            0,
            0,
            MemoryModel::SequentialConsistency,
            6,
        )
        .err()
        .expect("out-of-range mutex must be rejected");
        assert!(matches!(mutex_err, CheckError::IllFormed { .. }));
    }

    #[test]
    fn write_reg_add_keeps_values_beyond_i32() {
        let checker = run_checker(
            vec![vec![
                Op::WriteConst {
                    var: 0,
                    val: v(i32::MAX as i64),
                },
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: v(1),
                },
            ]],
            1,
            1,
            0,
            MemoryModel::SequentialConsistency,
            6,
            |mem, _| mem[0] == v(i32::MAX as i64 + 1),
        );
        assert_eq!(checker.explored_traces, 1);
        assert!(checker.bug_traces.is_empty());
        assert_eq!(checker.finished_obs[0].0, vec![v(i32::MAX as i64 + 1)]);
    }

    #[test]
    fn unlock_races_with_lock_of_the_same_mutex() {
        let unlock = StepAction::Instruction(Op::Unlock { mutex: 0 });
        let lock = StepAction::Instruction(Op::Lock { mutex: 0 });
        assert!(is_race_conflict(
            &unlock,
            &lock,
            0,
            MemoryModel::SequentialConsistency,
            None,
            None,
            false,
            false,
        ));
    }

    #[test]
    fn parses_and_checks_an_external_program() {
        let loaded = parse_program(
            "\
model sc
vars 1
regs 1
mutexes 0
max_steps 8
thread
read 0 0
wra 0 0 1
end
thread
read 0 0
wra 0 0 1
end
require mem 0 2
",
        )
        .expect("sample program parses");
        let requires = loaded.requires.clone();
        let checker = run_checker(
            loaded.threads,
            loaded.num_vars,
            loaded.num_regs,
            loaded.num_mutexes,
            loaded.model,
            loaded.max_steps,
            move |mem, regs| require_holds(&requires, mem, regs),
        );
        assert!(!checker.bug_traces.is_empty());
        assert!(checker.deadlock_traces.is_empty());
    }

    #[test]
    fn rejects_a_broken_program_file() {
        let err = parse_program("model sc\nvars 1\n")
            .err()
            .expect("incomplete program must be rejected");
        assert!(matches!(err, CheckError::Input(_)));
    }

    #[test]
    fn deep_cycle_reaches_the_bound_without_stack_overflow() {
        let checker = run_checker(
            vec![vec![Op::JumpIfZero {
                reg: 0,
                target_pc: 0,
            }]],
            1,
            1,
            0,
            MemoryModel::SequentialConsistency,
            20_000,
            |_, _| true,
        );
        assert_eq!(checker.explored_traces, 0);
        assert_eq!(checker.pruned_by_bound, 1);
        assert!(checker.deadlock_traces.is_empty());
    }

    #[test]
    fn max_steps_zero_prunes_a_nonterminal_program() {
        let checker = run_checker(
            vec![vec![Op::Fence]],
            0,
            0,
            0,
            MemoryModel::SequentialConsistency,
            0,
            |_, _| true,
        );
        assert_eq!(checker.explored_traces, 0);
        assert_eq!(checker.pruned_by_bound, 1);
    }

    #[test]
    fn finished_trace_at_the_bound_is_kept() {
        let checker = run_checker(
            vec![vec![Op::Fence]],
            0,
            0,
            0,
            MemoryModel::SequentialConsistency,
            1,
            |_, _| true,
        );
        assert_eq!(checker.explored_traces, 1);
        assert_eq!(checker.pruned_by_bound, 0);
    }

    #[test]
    fn fence_is_a_noop_in_sequential_consistency() {
        let checker = run_checker(
            vec![vec![
                Op::WriteConst { var: 0, val: v(1) },
                Op::Fence,
                Op::Read { var: 0, reg: 0 },
            ]],
            1,
            1,
            0,
            MemoryModel::SequentialConsistency,
            8,
            |_mem, regs| regs[0][0] == v(1),
        );
        assert_eq!(checker.explored_traces, 1);
        assert!(checker.bug_traces.is_empty());
    }

    #[test]
    fn tso_cas_waits_for_an_empty_buffer() {
        let checker = run_checker(
            vec![vec![
                Op::WriteConst { var: 0, val: v(1) },
                Op::Cas {
                    var: 0,
                    expected: v(1),
                    new_val: v(2),
                    success_reg: 0,
                },
            ]],
            1,
            1,
            0,
            MemoryModel::Tso,
            8,
            |mem, regs| mem[0] == v(2) && regs[0][0] == v(1),
        );
        assert!(checker.explored_traces > 0);
        assert!(checker.bug_traces.is_empty());
        assert!(checker.deadlock_traces.is_empty());
    }

    #[test]
    fn tso_unlock_is_allowed_with_a_nonempty_buffer() {
        let checker = run_checker(
            vec![vec![
                Op::Lock { mutex: 0 },
                Op::WriteConst { var: 0, val: v(1) },
                Op::Unlock { mutex: 0 },
            ]],
            1,
            0,
            1,
            MemoryModel::Tso,
            8,
            |mem, _| mem[0] == v(1),
        );
        assert!(checker.explored_traces > 0);
        assert!(checker.bug_traces.is_empty());
        assert!(checker.deadlock_traces.is_empty());
    }

    #[test]
    fn backward_jump_can_finish_within_the_bound() {
        let checker = run_checker(
            vec![vec![
                Op::Read { var: 0, reg: 0 },
                Op::WriteConst { var: 0, val: v(1) },
                Op::JumpIfZero {
                    reg: 0,
                    target_pc: 0,
                },
            ]],
            1,
            1,
            0,
            MemoryModel::SequentialConsistency,
            8,
            |mem, regs| mem[0] == v(1) && regs[0][0] == v(1),
        );
        assert_eq!(checker.explored_traces, 1);
        assert!(checker.bug_traces.is_empty());
    }
}
