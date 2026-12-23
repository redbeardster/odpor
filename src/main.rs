use std::collections::{BTreeMap, HashSet};

type Pid = usize;
type Var = usize;
type MutexId = usize;
type Reg = usize;
type Val = i32;
type VectorClock = Vec<usize>;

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
    /// Атомарный Compare-And-Swap: если memory[var] == expected, пишет new_val и ставит success_reg = 1
    Cas {
        var: Var,
        expected: Val,
        new_val: Val,
        success_reg: Reg,
    },
    /// Захват мьютекса (блокирует поток, если мьютекс занят)
    Lock {
        mutex: MutexId,
    },
    /// Освобождение мьютекса
    Unlock {
        mutex: MutexId,
    },
}

/// Идентификатор ресурса для отслеживания конфликтов в ODPOR
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Resource {
    Memory(Var),
    Mutex(MutexId),
}

impl Op {
    fn resource(&self, num_vars: usize) -> (Resource, usize) {
        match *self {
            Op::Read { var, .. }
            | Op::WriteConst { var, .. }
            | Op::WriteRegAdd { var, .. }
            | Op::Cas { var, .. } => (Resource::Memory(var), var),
            Op::Lock { mutex } | Op::Unlock { mutex } => (Resource::Mutex(mutex), num_vars + mutex),
        }
    }

    fn is_write(&self) -> bool {
        !matches!(self, Op::Read { .. })
    }
}

fn dependent(op1: Op, op2: Op, num_vars: usize) -> bool {
    let (r1, _) = op1.resource(num_vars);
    let (r2, _) = op2.resource(num_vars);
    r1 == r2 && (op1.is_write() || op2.is_write())
}

/// Для поиска гонок (detect_race): два Lock(m) конкурируют напрямую,
/// промежуточный Unlock(m) не отменяет гонку между ними!
fn is_race_conflict(op1: Op, op2: Op, num_vars: usize) -> bool {
    match (op1, op2) {
        (Op::Lock { mutex: m1 }, Op::Lock { mutex: m2 }) => m1 == m2,
        (Op::Unlock { .. }, _) | (_, Op::Unlock { .. }) => false,
        _ => dependent(op1, op2, num_vars),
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
                .map_or(false, |child| child.is_covered(rest)),
        }
    }

    fn remove_sleeping_root(&mut self, sleep: &HashSet<Pid>) {
        self.children.retain(|pid, _| !sleep.contains(pid));
    }
}

#[derive(Clone, Debug)]
struct Event {
    pid: Pid,
    op: Op,
    vc: VectorClock,
}

enum UndoInfo {
    Reg {
        reg: Reg,
        old_val: Val,
    },
    Mem {
        var: Var,
        old_val: Val,
    },
    Cas {
        var: Var,
        old_mem: Val,
        reg: Reg,
        old_reg: Val,
    },
    Mutex {
        mutex: MutexId,
        old_owner: Option<Pid>,
    },
}

struct ModelChecker<F> {
    program: Vec<Vec<Op>>,
    num_vars: usize,
    num_regs: usize,
    num_mutexes: usize,
    invariant: F,
    explored_traces: usize,
    bug_traces: Vec<(Vec<(Pid, Op)>, Vec<Val>)>,
    deadlock_traces: Vec<Vec<(Pid, Op)>>,
}

impl<F> ModelChecker<F>
where
    F: Fn(&[Val], &[Vec<Val>]) -> bool,
{
    fn new(
        program: Vec<Vec<Op>>,
        num_vars: usize,
        num_regs: usize,
        num_mutexes: usize,
        invariant: F,
    ) -> Self {
        Self {
            program,
            num_vars,
            num_regs,
            num_mutexes,
            invariant,
            explored_traces: 0,
            bug_traces: Vec::new(),
            deadlock_traces: Vec::new(),
        }
    }

    fn run(&mut self) {
        let num_procs = self.program.len();
        let total_resources = self.num_vars + self.num_mutexes;
        self.explore(
            &mut Vec::new(),
            &mut vec![0; num_procs],
            &mut vec![0; self.num_vars],
            &mut vec![vec![0; self.num_regs]; num_procs],
            &mut vec![None; self.num_mutexes],
            &mut vec![vec![0; num_procs]; num_procs],
            &mut vec![vec![0; num_procs]; total_resources],
            &mut vec![vec![0; num_procs]; total_resources],
            HashSet::new(),
            WakeupTree::default(),
        );
    }

    /// Процесс активен, только если у него остались инструкции И он не заблокирован на чужом мьютексе
    fn get_enabled(&self, pc: &[usize], mutex_owners: &[Option<Pid>]) -> Vec<Pid> {
        (0..self.program.len())
            .filter(|&pid| {
                if let Some(&op) = self.program[pid].get(pc[pid]) {
                    match op {
                        Op::Lock { mutex } => mutex_owners[mutex].is_none(),
                        _ => true,
                    }
                } else {
                    false
                }
            })
            .collect()
    }

    fn update_sleep(&self, sleep: &HashSet<Pid>, executed_op: Op, pc: &[usize]) -> HashSet<Pid> {
        sleep
            .iter()
            .copied()
            .filter(|&q| {
                if let Some(&q_op) = self.program[q].get(pc[q]) {
                    !dependent(q_op, executed_op, self.num_vars)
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

    fn apply_op(
        op: Op,
        pid: Pid,
        memory: &mut [Val],
        regs: &mut [Vec<Val>],
        mutex_owners: &mut [Option<Pid>],
    ) -> UndoInfo {
        match op {
            Op::Read { var, reg } => {
                let old_val = regs[pid][reg];
                regs[pid][reg] = memory[var];
                UndoInfo::Reg { reg, old_val }
            }
            Op::WriteConst { var, val } => {
                let old_val = memory[var];
                memory[var] = val;
                UndoInfo::Mem { var, old_val }
            }
            Op::WriteRegAdd { var, reg, delta } => {
                let old_val = memory[var];
                memory[var] = regs[pid][reg] + delta;
                UndoInfo::Mem { var, old_val }
            }
            Op::Cas {
                var,
                expected,
                new_val,
                success_reg,
            } => {
                let old_mem = memory[var];
                let old_reg = regs[pid][success_reg];
                if memory[var] == expected {
                    memory[var] = new_val;
                    regs[pid][success_reg] = 1;
                } else {
                    regs[pid][success_reg] = 0;
                }
                UndoInfo::Cas {
                    var,
                    old_mem,
                    reg: success_reg,
                    old_reg,
                }
            }
            Op::Lock { mutex } => {
                let old_owner = mutex_owners[mutex];
                mutex_owners[mutex] = Some(pid);
                UndoInfo::Mutex { mutex, old_owner }
            }
            Op::Unlock { mutex } => {
                let old_owner = mutex_owners[mutex];
                mutex_owners[mutex] = None;
                UndoInfo::Mutex { mutex, old_owner }
            }
        }
    }

    fn undo_op(
        pid: Pid,
        undo: UndoInfo,
        memory: &mut [Val],
        regs: &mut [Vec<Val>],
        mutex_owners: &mut [Option<Pid>],
    ) {
        match undo {
            UndoInfo::Reg { reg, old_val } => regs[pid][reg] = old_val,
            UndoInfo::Mem { var, old_val } => memory[var] = old_val,
            UndoInfo::Cas {
                var,
                old_mem,
                reg,
                old_reg,
            } => {
                memory[var] = old_mem;
                regs[pid][reg] = old_reg;
            }
            UndoInfo::Mutex { mutex, old_owner } => mutex_owners[mutex] = old_owner,
        }
    }

    fn detect_race(
        &self,
        execution: &[Event],
        pid: Pid,
        op: Op,
        proc_vc: &[VectorClock],
    ) -> Vec<(usize, Vec<Pid>)> {
        let mut races = Vec::new();
        let pid_clock = &proc_vc[pid];

        for j in (0..execution.len()).rev() {
                   let ev_j = &execution[j];
                   if ev_j.pid == pid || !is_race_conflict(ev_j.op, op, self.num_vars) {
                       continue;
                   }

                   let j_time = j + 1;
                   let mut is_causal = pid_clock[ev_j.pid] >= j_time;

                   if !is_causal {
                       for ev_k in &execution[j + 1..] {
                           if is_race_conflict(ev_j.op, ev_k.op, self.num_vars)
                               && ev_k.vc[ev_j.pid] >= j_time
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
                seq.push(pid);
                races.push((j, seq));
            }
        }
        races
    }

    #[allow(clippy::too_many_arguments)]
    fn explore(
        &mut self,
        execution: &mut Vec<Event>,
        pc: &mut Vec<usize>,
        memory: &mut Vec<Val>,
        regs: &mut Vec<Vec<Val>>,
        mutex_owners: &mut Vec<Option<Pid>>,
        proc_vc: &mut Vec<VectorClock>,
        last_write_vc: &mut Vec<VectorClock>,
        last_read_vc: &mut Vec<VectorClock>,
        mut sleep: HashSet<Pid>,
        mut w: WakeupTree,
    ) -> Vec<(usize, Vec<Pid>)> {
        let mut pending_races = Vec::new();
        let depth = execution.len();

        w.remove_sleeping_root(&sleep);

        let enabled = self.get_enabled(pc, mutex_owners);
        let enabled_not_sleep: Vec<Pid> = enabled
            .iter()
            .copied()
            .filter(|p| !sleep.contains(p))
            .collect();

        if enabled_not_sleep.is_empty() {
            if enabled.is_empty() {
                // Проверяем: все ли потоки дошли до конца, или кто-то завис в Deadlock?
                let all_finished = (0..self.program.len()).all(|p| pc[p] == self.program[p].len());
                if all_finished {
                    self.explored_traces += 1;
                    if !(self.invariant)(memory, regs) {
                        let trace = execution.iter().map(|e| (e.pid, e.op)).collect();
                        self.bug_traces.push((trace, memory.clone()));
                    }
                } else {
                    // Зафиксирован Deadlock!
                    let trace = execution.iter().map(|e| (e.pid, e.op)).collect();
                    self.deadlock_traces.push(trace);
                }
            }
            return pending_races;
        }
        if w.children.is_empty() {
            w.is_leaf = false;
            w.children
                .insert(enabled_not_sleep[0], WakeupTree::default());
        }
        let mut processed = HashSet::new();
        loop {
            let next_p = w
                .children
                .keys()
                .copied()
                .find(|p| !processed.contains(p) && !sleep.contains(p) && enabled.contains(p));

            let Some(p) = next_p else { break };
            processed.insert(p);
            let idx = pc[p];
            let op = self.program[p][idx];
            let (_, res_idx) = op.resource(self.num_vars);
            for (ancestor_depth, seq) in self.detect_race(execution, p, op, proc_vc) {
                if ancestor_depth == depth {
                    if !w.is_covered(&seq) {
                        w.insert(&seq);
                    }
                } else {
                    pending_races.push((ancestor_depth, seq));
                }
            }
            let new_sleep = self.update_sleep(&sleep, op, pc);
            let child_w = w.children.remove(&p).unwrap_or_default();
            let old_proc_vc = proc_vc[p].clone();
            let old_write_vc = last_write_vc[res_idx].clone();
            let old_read_vc = last_read_vc[res_idx].clone();
            let mut event_vc = old_proc_vc.clone();
            Self::merge_vc(&mut event_vc, &old_write_vc);
            if op.is_write() {
                Self::merge_vc(&mut event_vc, &old_read_vc);
            }
            event_vc[p] = depth + 1;
            proc_vc[p] = event_vc.clone();
            if op.is_write() {
                last_write_vc[res_idx] = event_vc.clone();
                last_read_vc[res_idx].fill(0);
            } else {
                last_read_vc[res_idx][p] = depth + 1;
            }
            let undo_info = Self::apply_op(op, p, memory, regs, mutex_owners);
            execution.push(Event {
                pid: p,
                op,
                vc: event_vc,
            });
            pc[p] += 1;
            let child_races = self.explore(
                execution,
                pc,
                memory,
                regs,
                mutex_owners,
                proc_vc,
                last_write_vc,
                last_read_vc,
                new_sleep,
                child_w,
            );
            pc[p] -= 1;
            execution.pop();
            Self::undo_op(p, undo_info, memory, regs, mutex_owners);
            proc_vc[p] = old_proc_vc;
            last_write_vc[res_idx] = old_write_vc;
            last_read_vc[res_idx] = old_read_vc;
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
fn main() {
    println!("=== ТЕСТ 1: Инкремент x = x + 1 под защитой мьютекса ===");
    let safe_program = vec![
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
    let mut checker1 = ModelChecker::new(safe_program, 1, 1, 1, |mem, _| mem[0] == 2);
    checker1.run();
    println!(
        "Проверено трасс: {}, Нарушений инварианта: {}, Deadlocks: {}\n",
        checker1.explored_traces,
        checker1.bug_traces.len(),
        checker1.deadlock_traces.len()
    );
    println!("=== ТЕСТ 2: Поиск Deadlock (перекрёстный захват мьютексов) ===");
    let deadlock_program = vec![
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
    let mut checker2 = ModelChecker::new(deadlock_program, 0, 0, 2, |_, _| true);
    checker2.run();
    println!(
        "Завершённых трасс: {}, Найдено Deadlocks: {}",
        checker2.explored_traces,
        checker2.deadlock_traces.len()
    );
    for (i, trace) in checker2.deadlock_traces.iter().enumerate() {
        println!("\nDeadlock #{}:", i + 1);
        for (pid, op) in trace {
            println!("  Поток {}: {:?}", pid + 1, op);
        }
    }
}
