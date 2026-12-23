use std::collections::{BTreeMap, HashSet};

type Pid = usize;
type Var = usize;
type Reg = usize;
type Val = i32;
type VectorClock = Vec<usize>;

#[derive(Clone, Copy, Debug)]
enum Op {
    /// Прочитать глобальную переменную `var` в локальный регистр `reg` процесса
    Read { var: Var, reg: Reg },
    /// Записать константу `val` в глобальную переменную `var`
    WriteConst { var: Var, val: Val },
    /// Записать `(reg + delta)` в глобальную переменную `var`
    WriteRegAdd { var: Var, reg: Reg, delta: Val },
}

impl Op {
    fn var(&self) -> Var {
        match *self {
            Op::Read { var, .. } | Op::WriteConst { var, .. } | Op::WriteRegAdd { var, .. } => var,
        }
    }

    fn is_write(&self) -> bool {
        !matches!(self, Op::Read { .. })
    }
}

/// Два действия зависимы, если обращаются к одной переменной и хотя бы одно из них — запись
fn dependent(op1: Op, op2: Op) -> bool {
    op1.var() == op2.var() && (op1.is_write() || op2.is_write())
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
    action_idx: usize,
    op: Op,
    vc: VectorClock,
}

struct ModelChecker<F> {
    program: Vec<Vec<Op>>,
    num_vars: usize,
    num_regs: usize,
    invariant: F,
    explored_traces: usize,
    bug_traces: Vec<(Vec<(Pid, Op)>, Vec<Val>)>,
}

impl<F> ModelChecker<F>
where
    F: Fn(&[Val], &[Vec<Val>]) -> bool,
{
    fn new(program: Vec<Vec<Op>>, num_vars: usize, num_regs: usize, invariant: F) -> Self {
        Self {
            program,
            num_vars,
            num_regs,
            invariant,
            explored_traces: 0,
            bug_traces: Vec::new(),
        }
    }

    fn run(&mut self) {
        let num_procs = self.program.len();
        self.explore(
            &mut Vec::new(),
            &mut vec![0; num_procs],
            &mut vec![0; self.num_vars],
            &mut vec![vec![0; self.num_regs]; num_procs],
            &mut vec![vec![0; num_procs]; num_procs],
            &mut vec![vec![0; num_procs]; self.num_vars],
            &mut vec![vec![0; num_procs]; self.num_vars],
            HashSet::new(),
            WakeupTree::default(),
        );
    }

    fn get_enabled(&self, pc: &[usize]) -> Vec<Pid> {
        (0..self.program.len())
            .filter(|&pid| pc[pid] < self.program[pid].len())
            .collect()
    }

    fn update_sleep(&self, sleep: &HashSet<Pid>, executed_op: Op, pc: &[usize]) -> HashSet<Pid> {
        sleep
            .iter()
            .copied()
            .filter(|&q| {
                if let Some(&q_op) = self.program[q].get(pc[q]) {
                    !dependent(q_op, executed_op)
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

    /// Выполняет операцию над памятью/регистрами и возвращает старое значение для отката
    fn apply_op(op: Op, pid: Pid, memory: &mut [Val], regs: &mut [Vec<Val>]) -> (bool, usize, Val) {
        match op {
            Op::Read { var, reg } => {
                let old = regs[pid][reg];
                regs[pid][reg] = memory[var];
                (false, reg, old) // false = изменён регистр
            }
            Op::WriteConst { var, val } => {
                let old = memory[var];
                memory[var] = val;
                (true, var, old) // true = изменена глобальная память
            }
            Op::WriteRegAdd { var, reg, delta } => {
                let old = memory[var];
                memory[var] = regs[pid][reg] + delta;
                (true, var, old)
            }
        }
    }

    fn undo_op(pid: Pid, undo_info: (bool, usize, Val), memory: &mut [Val], regs: &mut [Vec<Val>]) {
        let (is_mem, idx, old_val) = undo_info;
        if is_mem {
            memory[idx] = old_val;
        } else {
            regs[pid][idx] = old_val;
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
            if ev_j.pid == pid || !dependent(ev_j.op, op) {
                continue;
            }

            let j_time = j + 1;
            let mut is_causal = pid_clock[ev_j.pid] >= j_time;

            if !is_causal {
                for ev_k in &execution[j + 1..] {
                    if dependent(ev_j.op, ev_k.op) && ev_k.vc[ev_j.pid] >= j_time {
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
        proc_vc: &mut Vec<VectorClock>,
        last_write_vc: &mut Vec<VectorClock>,
        last_read_vc: &mut Vec<VectorClock>,
        mut sleep: HashSet<Pid>,
        mut w: WakeupTree,
    ) -> Vec<(usize, Vec<Pid>)> {
        let mut pending_races = Vec::new();
        let depth = execution.len();

        w.remove_sleeping_root(&sleep);

        let enabled = self.get_enabled(pc);
        let enabled_not_sleep: Vec<Pid> = enabled
            .iter()
            .copied()
            .filter(|p| !sleep.contains(p))
            .collect();

        if enabled_not_sleep.is_empty() {
            if enabled.is_empty() {
                self.explored_traces += 1;
                // Проверяем инвариант в финальном состоянии
                if !(self.invariant)(memory, regs) {
                    let trace = execution.iter().map(|e| (e.pid, e.op)).collect();
                    self.bug_traces.push((trace, memory.clone()));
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
                .find(|p| !processed.contains(p) && !sleep.contains(p));

            let Some(p) = next_p else { break };
            processed.insert(p);

            let idx = pc[p];
            let op = self.program[p][idx];
            let var = op.var();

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

            // Сохраняем старые векторные часы для отката
            let old_proc_vc = proc_vc[p].clone();
            let old_write_vc = last_write_vc[var].clone();
            let old_read_vc = last_read_vc[var].clone();

            let mut event_vc = old_proc_vc.clone();
            Self::merge_vc(&mut event_vc, &old_write_vc);
            if op.is_write() {
                // Запись синхронизируется со всеми предыдущими чтениями
                Self::merge_vc(&mut event_vc, &old_read_vc);
            }
            event_vc[p] = depth + 1;

            proc_vc[p] = event_vc.clone();
            if op.is_write() {
                last_write_vc[var] = event_vc.clone();
                last_read_vc[var].fill(0); // Новая запись сбрасывает вектор чтений
            } else {
                last_read_vc[var][p] = depth + 1;
            }

            let undo_info = Self::apply_op(op, p, memory, regs);
            execution.push(Event {
                pid: p,
                action_idx: idx,
                op,
                vc: event_vc,
            });
            pc[p] += 1;

            let child_races = self.explore(
                execution,
                pc,
                memory,
                regs,
                proc_vc,
                last_write_vc,
                last_read_vc,
                new_sleep,
                child_w,
            );

            // Откатываем память, регистры, pc и векторные часы
            pc[p] -= 1;
            execution.pop();
            Self::undo_op(p, undo_info, memory, regs);
            proc_vc[p] = old_proc_vc;
            last_write_vc[var] = old_write_vc;
            last_read_vc[var] = old_read_vc;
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
    // Пример: 3 потока.
    // Потоки 1 и 2 делают неатомарный инкремент переменной x (var 0): r0 = x; x = r0 + 1
    // Поток 3 просто читает x в свой регистр r0 (не конфликтует с чтениями потоков 1 и 2!)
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
        vec![Op::Read { var: 0, reg: 0 }],
    ];
    // Инвариант: после завершения двух инкрементов x должно быть равно 2
    let mut checker = ModelChecker::new(program, 1, 1, |mem, _regs| mem[0] == 2);
    checker.run();
    println!(
        "Всего проверено уникальных трасс: {}",
        checker.explored_traces
    );
    println!("Найдено нарушений инварианта: {}", checker.bug_traces.len());
    for (i, (trace, final_mem)) in checker.bug_traces.iter().enumerate() {
        println!("\nКонтрпример #{} (финальное x = {}):", i + 1, final_mem[0]);
        for (pid, op) in trace {
            println!("  Поток {}: {:?}", pid + 1, op);
        }
    }
}
