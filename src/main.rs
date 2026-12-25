use std::collections::{BTreeMap, HashSet, VecDeque};
use std::env;
use std::fs;

type Pid = usize;
type Var = usize;
type MutexId = usize;
type Reg = usize;
type Val = i32;
type VectorClock = Vec<usize>;
type BugTrace = (Vec<(Pid, StepAction)>, Vec<Val>, Vec<Vec<Val>>);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MemoryModel {
    SequentialConsistency,
    Tso,
}

#[derive(Clone, Copy, Debug)]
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

#[derive(Clone, Copy, Debug)]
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
        match *self {
            StepAction::FlushBuffer => {
                let v = buffer_head_var.expect("FlushBuffer called on empty buffer");
                (Resource::Memory(v), Some(v))
            }
            StepAction::Instruction(op) => match op {
                Op::Read { var, .. } => (Resource::Memory(var), Some(var)),
                Op::WriteConst { var, .. } | Op::WriteRegAdd { var, .. } => {
                    if model == MemoryModel::Tso {
                        (Resource::Local, None)
                    } else {
                        (Resource::Memory(var), Some(var))
                    }
                }
                Op::Cas { var, .. } => (Resource::Memory(var), Some(var)),
                Op::Lock { mutex } | Op::Unlock { mutex } => {
                    (Resource::Mutex(mutex), Some(num_vars + mutex))
                }
                Op::JumpIfZero { .. } | Op::Fence => (Resource::Local, None),
            },
        }
    }

    fn is_global_write(&self, model: MemoryModel) -> bool {
        match *self {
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
    a1: StepAction,
    a2: StepAction,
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
    a1: StepAction,
    a2: StepAction,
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
    match (a1, a2) {
        (
            StepAction::Instruction(Op::Lock { mutex: m1 }),
            StepAction::Instruction(Op::Lock { mutex: m2 }),
        ) => m1 == m2,
        (StepAction::Instruction(Op::Unlock { .. }), _)
        | (_, StepAction::Instruction(Op::Unlock { .. })) => false,
        _ => dependent(a1, a2, num_vars, model, v1, v2),
    }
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

    fn export(&self, filename: &str) {
        if self.enabled {
            let content = format!(
                "digraph ODPOR {{\n  rankdir=TB;\n{}\n}}\n",
                self.lines.join("\n")
            );
            let _ = fs::write(filename, content);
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
        }
    }

    fn run(&mut self, dot_file: Option<&str>) {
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
            &mut vec![0; self.num_vars],
            &mut vec![vec![0; self.num_regs]; real_procs],
            &mut vec![None; self.num_mutexes],
            &mut vec![VecDeque::new(); real_procs],
            &mut vec![vec![0; total_actors]; total_actors],
            &mut vec![vec![0; total_actors]; total_resources],
            &mut vec![vec![0; total_actors]; total_resources],
            HashSet::new(),
            WakeupTree::default(),
        );

        if let Some(path) = dot_file {
            self.tracer.export(path);
        }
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
                .map(|&op| (StepAction::Instruction(op), None))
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
                    if let Some(&op) = self.program[actor].get(pc[actor]) {
                        match op {
                            Op::Lock { mutex } => {
                                mutex_owners[mutex].is_none() && store_buffers[actor].is_empty()
                            }
                            Op::Unlock { mutex } => mutex_owners[mutex] == Some(actor),
                            Op::Cas { .. } | Op::Fence => store_buffers[actor].is_empty(),
                            _ => true,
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
        executed_action: StepAction,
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
                    let q_local = self.is_local_read(q, q_action, store_buffers);
                    if q_local || executed_local {
                        true
                    } else {
                        !dependent(
                            q_action,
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
            && let Some(&(_, val)) = store_buffers[pid].iter().rev().find(|&&(v, _)| v == var)
        {
            return val;
        }
        memory[var]
    }

    fn is_local_read(
        &self,
        actor: Pid,
        action: StepAction,
        store_buffers: &[VecDeque<(Var, Val)>],
    ) -> bool {
        if self.model != MemoryModel::Tso || actor >= self.program.len() {
            return false;
        }
        match action {
            StepAction::Instruction(Op::Read { var, .. }) => {
                store_buffers[actor].iter().any(|&(v, _)| v == var)
            }
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_step(
        &self,
        actor: Pid,
        action: StepAction,
        pc: &mut [usize],
        memory: &mut [Val],
        regs: &mut [Vec<Val>],
        mutex_owners: &mut [Option<Pid>],
        store_buffers: &mut [VecDeque<(Var, Val)>],
    ) -> UndoInfo {
        let real_procs = self.program.len();
        match action {
            StepAction::FlushBuffer => {
                let owner = actor - real_procs;
                let (var, val) = store_buffers[owner].pop_front().unwrap();
                let old_mem = memory[var];
                memory[var] = val;
                UndoInfo::BufferPop { var, val: old_mem }
            }
            StepAction::Instruction(op) => {
                let old_pc = pc[actor];
                pc[actor] += 1;
                match op {
                    Op::Read { var, reg } => {
                        let old_val = regs[actor][reg];
                        regs[actor][reg] = self.read_mem(actor, var, memory, store_buffers);
                        UndoInfo::Reg {
                            old_pc,
                            reg,
                            old_val,
                        }
                    }
                    Op::WriteConst { var, val } => {
                        if self.model == MemoryModel::Tso {
                            store_buffers[actor].push_back((var, val));
                            UndoInfo::BufferPush { old_pc }
                        } else {
                            let old_val = memory[var];
                            memory[var] = val;
                            UndoInfo::Mem {
                                old_pc,
                                var,
                                old_val,
                            }
                        }
                    }
                    Op::WriteRegAdd { var, reg, delta } => {
                        let new_val = regs[actor][reg] + delta;
                        if self.model == MemoryModel::Tso {
                            store_buffers[actor].push_back((var, new_val));
                            UndoInfo::BufferPush { old_pc }
                        } else {
                            let old_val = memory[var];
                            memory[var] = new_val;
                            UndoInfo::Mem {
                                old_pc,
                                var,
                                old_val,
                            }
                        }
                    }
                    Op::Cas {
                        var,
                        expected,
                        new_val,
                        success_reg,
                    } => {
                        let old_mem = memory[var];
                        let old_reg = regs[actor][success_reg];
                        if memory[var] == expected {
                            memory[var] = new_val;
                            regs[actor][success_reg] = 1;
                        } else {
                            regs[actor][success_reg] = 0;
                        }
                        UndoInfo::Cas {
                            old_pc,
                            var,
                            old_mem,
                            reg: success_reg,
                            old_reg,
                        }
                    }
                    Op::Lock { mutex } => {
                        let old_owner = mutex_owners[mutex];
                        mutex_owners[mutex] = Some(actor);
                        UndoInfo::Mutex {
                            old_pc,
                            mutex,
                            old_owner,
                        }
                    }
                    Op::Unlock { mutex } => {
                        let old_owner = mutex_owners[mutex];
                        mutex_owners[mutex] = None;
                        UndoInfo::Mutex {
                            old_pc,
                            mutex,
                            old_owner,
                        }
                    }
                    Op::JumpIfZero { reg, target_pc } => {
                        if regs[actor][reg] == 0 {
                            pc[actor] = target_pc;
                        }
                        UndoInfo::PcOnly { old_pc }
                    }
                    Op::Fence => UndoInfo::None,
                }
            }
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn undo_step(
        &self,
        actor: Pid,
        undo: UndoInfo,
        pc: &mut [usize],
        memory: &mut [Val],
        regs: &mut [Vec<Val>],
        mutex_owners: &mut [Option<Pid>],
        store_buffers: &mut [VecDeque<(Var, Val)>],
    ) {
        let real_procs = self.program.len();
        match undo {
            UndoInfo::None => pc[actor] -= 1,
            UndoInfo::PcOnly { old_pc } => pc[actor] = old_pc,
            UndoInfo::Reg {
                old_pc,
                reg,
                old_val,
            } => {
                pc[actor] = old_pc;
                regs[actor][reg] = old_val;
            }
            UndoInfo::Mem {
                old_pc,
                var,
                old_val,
            } => {
                pc[actor] = old_pc;
                memory[var] = old_val;
            }
            UndoInfo::BufferPush { old_pc } => {
                pc[actor] = old_pc;
                store_buffers[actor].pop_back();
            }
            UndoInfo::BufferPop { var, val: old_mem } => {
                let owner = actor - real_procs;
                let flushed_val = memory[var];
                memory[var] = old_mem;
                store_buffers[owner].push_front((var, flushed_val));
            }
            UndoInfo::Cas {
                old_pc,
                var,
                old_mem,
                reg,
                old_reg,
            } => {
                pc[actor] = old_pc;
                memory[var] = old_mem;
                regs[actor][reg] = old_reg;
            }
            UndoInfo::Mutex {
                old_pc,
                mutex,
                old_owner,
            } => {
                pc[actor] = old_pc;
                mutex_owners[mutex] = old_owner;
            }
        }
    }
    fn detect_race(
        &self,
        execution: &[Event],
        actor: Pid,
        action: StepAction,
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
                    ev_j.action,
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
                        ev_j.action,
                        ev_k.action,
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
        mut sleep: HashSet<Pid>,
        mut w: WakeupTree,
    ) -> Vec<(usize, Vec<Pid>)> {
        let mut pending_races = Vec::new();
        let depth = execution.len();
        w.remove_sleeping_root(&sleep);
        let enabled = self.get_enabled(pc, mutex_owners, store_buffers);
        let enabled_not_sleep: Vec<Pid> = enabled
            .iter()
            .copied()
            .filter(|p| !sleep.contains(p))
            .collect();
        if enabled.is_empty() {
            let all_finished = (0..self.program.len()).all(|p| pc[p] == self.program[p].len())
                && store_buffers.iter().all(|b| b.is_empty());
            if all_finished {
                self.explored_traces += 1;
                let obs = (memory.to_vec(), regs.to_vec());
                if !self.finished_obs.contains(&obs) {
                    self.finished_obs.push(obs);
                }
                if !(self.invariant)(memory, regs) {
                    let trace = execution.iter().map(|e| (e.pid, e.action)).collect();
                    self.bug_traces.push((trace, memory.clone(), regs.clone()));
                    self.tracer
                        .update_node(node_id, &format!("BUG! mem={:?}", memory), "#FFCDD2");
                } else {
                    self.tracer
                        .update_node(node_id, &format!("OK mem={:?}", memory), "#C8E6C9");
                }
            } else {
                let trace = execution.iter().map(|e| (e.pid, e.action)).collect();
                self.deadlock_traces.push(trace);
                self.tracer.update_node(node_id, "DEADLOCK!", "#FFCDD2");
            }
            return pending_races;
        }
        if depth >= self.max_steps {
            self.pruned_by_bound += 1;
            self.tracer
                .update_node(node_id, "Bound Exceeded", "#FFF9C4");
            return pending_races;
        }
        if enabled_not_sleep.is_empty() {
            self.tracer.update_node(node_id, "Sleep-Pruned", "#ECEFF1");
            return pending_races;
        }
        // A race may insert a sequence into a child that has not been
        // explored yet. That insertion must not drop an enabled process
        // outside the sleep set: the omitted continuation can be the only
        // linearization of its Mazurkiewicz class.
        w.is_leaf = false;
        for &pid in &enabled_not_sleep {
            w.children.entry(pid).or_default();
        }
        let real_procs = self.program.len();
        let mut processed = HashSet::new();
        loop {
            let next_p = w
                .children
                .keys()
                .copied()
                .find(|p| !processed.contains(p) && !sleep.contains(p) && enabled.contains(p));
            let Some(p) = next_p else { break };
            processed.insert(p);
            let (action, flushed_var) = self.actor_action(p, pc, store_buffers).unwrap();
            let local_access = self.is_local_read(p, action, store_buffers);
            let res_opt = if local_access {
                None
            } else {
                action.resource(self.num_vars, self.model, flushed_var).1
            };
            for (ancestor_depth, seq) in
                self.detect_race(execution, p, action, flushed_var, local_access, proc_vc)
            {
                if ancestor_depth == depth {
                    if !w.is_covered(&seq) {
                        w.insert(&seq);
                    }
                } else {
                    pending_races.push((ancestor_depth, seq));
                }
            }
            let new_sleep =
                self.update_sleep(&sleep, action, flushed_var, local_access, pc, store_buffers);
            let child_w = w.children.remove(&p).unwrap_or_default();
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
            let undo = self.apply_step(p, action, pc, memory, regs, mutex_owners, store_buffers);
            execution.push(Event {
                pid: p,
                action,
                flushed_var,
                local_access,
                vc: event_vc,
            });
            let child_races = self.explore(
                child_node,
                execution,
                pc,
                memory,
                regs,
                mutex_owners,
                store_buffers,
                proc_vc,
                last_write_vc,
                last_read_vc,
                new_sleep,
                child_w,
            );
            execution.pop();
            self.undo_step(p, undo, pc, memory, regs, mutex_owners, store_buffers);
            proc_vc[p] = old_proc_vc;
            if let Some(res_idx) = res_opt {
                last_write_vc[res_idx] = old_write_vc.unwrap();
                last_read_vc[res_idx] = old_read_vc.unwrap();
            }
            for (ancestor_depth, seq) in child_races {
                if ancestor_depth == depth {
                    if !w.is_covered(&seq) {
                        w.insert(&seq);
                    }
                } else {
                    pending_races.push((ancestor_depth, seq));
                }
            }
            sleep.insert(p);
        }
        pending_races
    }
}
fn spinlock_program() -> Vec<Vec<Op>> {
    let thread = vec![
        Op::Cas {
            var: 0,
            expected: 0,
            new_val: 1,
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
            delta: 1,
        },
        Op::WriteConst { var: 0, val: 0 },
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
    checker.run(None);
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
                    delta: 1,
                },
            ],
            vec![
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: 1,
                },
            ],
        ],
        1,
        1,
        0,
        MemoryModel::SequentialConsistency,
        8,
        |mem, _| mem[0] == 2,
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
                    delta: 1,
                },
                Op::Unlock { mutex: 0 },
            ],
            vec![
                Op::Lock { mutex: 0 },
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: 1,
                },
                Op::Unlock { mutex: 0 },
            ],
        ],
        1,
        1,
        1,
        MemoryModel::SequentialConsistency,
        16,
        |mem, _| mem[0] == 2,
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
        |mem, _| mem[1] == 2,
    );
    print_case(
        "store_buffering_sc",
        vec![
            vec![
                Op::WriteConst { var: 0, val: 1 },
                Op::Read { var: 1, reg: 0 },
            ],
            vec![
                Op::WriteConst { var: 1, val: 1 },
                Op::Read { var: 0, reg: 0 },
            ],
        ],
        2,
        1,
        0,
        MemoryModel::SequentialConsistency,
        8,
        |_mem, regs| !(regs[0][0] == 0 && regs[1][0] == 0),
    );
    print_case(
        "store_buffering_tso",
        vec![
            vec![
                Op::WriteConst { var: 0, val: 1 },
                Op::Read { var: 1, reg: 0 },
            ],
            vec![
                Op::WriteConst { var: 1, val: 1 },
                Op::Read { var: 0, reg: 0 },
            ],
        ],
        2,
        1,
        0,
        MemoryModel::Tso,
        20,
        |_mem, regs| !(regs[0][0] == 0 && regs[1][0] == 0),
    );
    print_case(
        "tso_forward",
        vec![vec![
            Op::WriteConst { var: 0, val: 1 },
            Op::Read { var: 0, reg: 0 },
        ]],
        1,
        1,
        0,
        MemoryModel::Tso,
        8,
        |_mem, regs| regs[0][0] == 1,
    );
    print_case(
        "tso_message",
        vec![
            vec![
                Op::WriteConst { var: 0, val: 1 },
                Op::WriteConst { var: 1, val: 1 },
            ],
            vec![Op::Read { var: 1, reg: 0 }, Op::Read { var: 0, reg: 1 }],
        ],
        2,
        2,
        0,
        MemoryModel::Tso,
        16,
        |_mem, regs| !(regs[1][0] == 1 && regs[1][1] == 0),
    );
    print_case(
        "partial_wakeup",
        vec![
            vec![
                Op::WriteConst { var: 0, val: 1 },
                Op::Read { var: 0, reg: 0 },
                Op::WriteConst { var: 1, val: 1 },
            ],
            vec![
                Op::WriteConst { var: 1, val: 1 },
                Op::Read { var: 1, reg: 0 },
                Op::Read { var: 0, reg: 1 },
            ],
            vec![
                Op::WriteConst { var: 1, val: 1 },
                Op::WriteConst { var: 0, val: 1 },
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

fn main() {
    if env::args().any(|arg| arg == "--outcomes") {
        print_outcomes();
        return;
    }
    println!("=== ТЕСТ 1: Lock-Free Spinlock на CAS (Sequential Consistency) ===");
    let spinlock_thread = vec![
        Op::Cas {
            var: 0,
            expected: 0,
            new_val: 1,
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
            delta: 1,
        },
        Op::WriteConst { var: 0, val: 0 },
    ];
    let mut checker_cas = ModelChecker::new(
        vec![spinlock_thread.clone(), spinlock_thread],
        2,
        2,
        0,
        MemoryModel::SequentialConsistency,
        14,
        true,
        |mem, _| mem[1] == 2,
    );
    checker_cas.run(Some("odpor_cas_tree.dot"));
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
            Op::WriteConst { var: 0, val: 1 },
            Op::Read { var: 1, reg: 0 },
        ],
        vec![
            Op::WriteConst { var: 1, val: 1 },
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
        |_mem, regs| !(regs[0][0] == 0 && regs[1][0] == 0),
    );
    checker_tso.run(None);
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
                expected: 0,
                new_val: 1,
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
                delta: 1,
            },
            Op::WriteConst { var: 0, val: 0 },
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
        checker.run(None);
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
                    delta: 1,
                },
                Op::Unlock { mutex: 0 },
            ],
            vec![
                Op::Lock { mutex: 0 },
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: 1,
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
            |mem, _| mem[0] == 2,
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
                    delta: 1,
                },
            ],
            vec![
                Op::Read { var: 0, reg: 0 },
                Op::WriteRegAdd {
                    var: 0,
                    reg: 0,
                    delta: 1,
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
            |mem, _| mem[0] == 2,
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
            |mem, _| mem[1] == 2,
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
                    expected: 0,
                    new_val: 1,
                    success_reg: 0,
                },
                Op::JumpIfZero {
                    reg: 0,
                    target_pc: 0,
                },
                Op::WriteConst { var: 1, val: 1 },
                Op::WriteConst { var: 0, val: 0 },
            ],
            vec![
                Op::Cas {
                    var: 0,
                    expected: 0,
                    new_val: 1,
                    success_reg: 0,
                },
                Op::JumpIfZero {
                    reg: 0,
                    target_pc: 0,
                },
                Op::Read { var: 1, reg: 1 },
                Op::WriteConst { var: 0, val: 0 },
            ],
        ];
        let checker = run_checker(
            program,
            2,
            2,
            0,
            MemoryModel::SequentialConsistency,
            20,
            |_, regs| regs[1][1] == 1,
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
                Op::WriteConst { var: 0, val: 1 },
                Op::Read { var: 0, reg: 0 },
                Op::WriteConst { var: 1, val: 1 },
            ],
            vec![
                Op::WriteConst { var: 1, val: 1 },
                Op::Read { var: 1, reg: 0 },
                Op::Read { var: 0, reg: 1 },
            ],
            vec![
                Op::WriteConst { var: 1, val: 1 },
                Op::WriteConst { var: 0, val: 1 },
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
        assert_eq!(checker.explored_traces, 99);
    }

    #[test]
    fn sc_store_buffering_forbids_both_zero() {
        let program = vec![
            vec![
                Op::WriteConst { var: 0, val: 1 },
                Op::Read { var: 1, reg: 0 },
            ],
            vec![
                Op::WriteConst { var: 1, val: 1 },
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
            |_mem, regs| !(regs[0][0] == 0 && regs[1][0] == 0),
        );
        assert!(checker.explored_traces > 0);
        assert!(checker.bug_traces.is_empty());
    }

    #[test]
    fn tso_store_buffering_finds_both_zero() {
        let program = vec![
            vec![
                Op::WriteConst { var: 0, val: 1 },
                Op::Read { var: 1, reg: 0 },
            ],
            vec![
                Op::WriteConst { var: 1, val: 1 },
                Op::Read { var: 0, reg: 0 },
            ],
        ];
        let checker = run_checker(program, 2, 1, 0, MemoryModel::Tso, 20, |_mem, regs| {
            !(regs[0][0] == 0 && regs[1][0] == 0)
        });
        assert!(!checker.bug_traces.is_empty());
    }

    #[test]
    fn tso_forwards_own_store_to_later_load() {
        let program = vec![vec![
            Op::WriteConst { var: 0, val: 1 },
            Op::Read { var: 0, reg: 0 },
        ]];
        let checker = run_checker(program, 1, 1, 0, MemoryModel::Tso, 8, |_mem, regs| {
            regs[0][0] == 1
        });
        assert!(checker.explored_traces > 0);
        assert!(checker.bug_traces.is_empty());
    }

    #[test]
    fn tso_preserves_message_passing() {
        let program = vec![
            vec![
                Op::WriteConst { var: 0, val: 1 },
                Op::WriteConst { var: 1, val: 1 },
            ],
            vec![Op::Read { var: 1, reg: 0 }, Op::Read { var: 0, reg: 1 }],
        ];
        let checker = run_checker(program, 2, 2, 0, MemoryModel::Tso, 16, |_mem, regs| {
            !(regs[1][0] == 1 && regs[1][1] == 0)
        });
        assert!(checker.explored_traces > 0);
        assert!(checker.bug_traces.is_empty());
    }
}
