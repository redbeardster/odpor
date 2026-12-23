use std::collections::{BTreeMap, HashSet};

type Pid = usize;
type Var = u8;
type Val = i32;
type Action = (Var, Val);
type VectorClock = Vec<usize>;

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

/// Запись о выполненном шаге в трассе
#[derive(Clone, Debug)]
struct Event {
    pid: Pid,
    action_idx: usize,
    var: Var,
    vc: VectorClock, // Векторные часы события (1-based индексы шагов; 0 = не происходило)
}

struct Odpor {
    program: Vec<Vec<Action>>,
    num_vars: usize,
    executions: Vec<Vec<(Pid, usize)>>,
}

impl Odpor {
    fn new(program: Vec<Vec<Action>>, num_vars: usize) -> Self {
        Self {
            program,
            num_vars,
            executions: Vec::new(),
        }
    }

    fn get_enabled(&self, pc: &[usize]) -> Vec<Pid> {
        (0..self.program.len())
            .filter(|&pid| pc[pid] < self.program[pid].len())
            .collect()
    }

    fn update_sleep(
        &self,
        sleep: &HashSet<Pid>,
        executed_var: Var,
        pc: &[usize],
    ) -> HashSet<Pid> {
        sleep
            .iter()
            .copied()
            .filter(|&q| {
                if let Some(&(q_var, _)) = self.program[q].get(pc[q]) {
                    q_var != executed_var
                } else {
                    true
                }
            })
            .collect()
    }

    /// Покомпонентный максимум двух векторных часов
    fn merge_vc(target: &mut VectorClock, other: &[usize]) {
        for (t, &o) in target.iter_mut().zip(other.iter()) {
            if o > *t {
                *t = o;
            }
        }
    }

    /// Поиск обратимых гонок с помощью векторных часов (без вложенных циклов)
    fn detect_race(
        &self,
        execution: &[Event],
        pid: Pid,
        var: Var,
        proc_vc: &[VectorClock],
    ) -> Vec<(usize, Vec<Pid>)> {
        let mut races = Vec::new();
        // Базовые часы процесса pid до конфликта с var (учитывают program order)
        let pid_clock = &proc_vc[pid];

        for j in (0..execution.len()).rev() {
            let ev_j = &execution[j];
            if ev_j.var != var || ev_j.pid == pid {
                continue;
            }

            // 1-based метка времени события j
            let j_time = j + 1;

            // Проверяем, не случилось ли ev_j причинно ДО текущего состояния pid
            // (через program order самого pid или через цепочку промежуточных конфликтов).
            // Если pid_clock[ev_j.pid] >= j_time, значит pid уже транзитивно зависит от ev_j.
            let mut is_causal = pid_clock[ev_j.pid] >= j_time;

            if !is_causal {
                // Проверяем, не заблокирована ли гонка промежуточным обращением к той же переменной var
                for ev_k in &execution[j + 1..] {
                    if ev_k.var == var && ev_k.vc[ev_j.pid] >= j_time {
                        is_causal = true;
                        break;
                    }
                }
            }

            if !is_causal {
                // Гонка обратима! Собираем минимальную последовательность seq:
                // в неё входят только события после j, от которых зависит pid (или которые не зависят от ev_j)
                let mut seq = Vec::new();
                for ev_k in &execution[j + 1..] {
                    // Событие k не должно зависеть от ev_j, иначе его нельзя выполнить до ev_j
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

    fn explore(
        &mut self,
        execution: &mut Vec<Event>,
        pc: &mut Vec<usize>,
        proc_vc: &mut Vec<VectorClock>,
        last_var_vc: &mut Vec<VectorClock>,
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
                let clean_exec = execution.iter().map(|e| (e.pid, e.action_idx)).collect();
                self.executions.push(clean_exec);
            }
            return pending_races;
        }

        if w.children.is_empty() {
            w.is_leaf = false;
            w.children.insert(enabled_not_sleep[0], WakeupTree::default());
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
            let (var, _) = self.program[p][idx];

            // 1. Ищем гонки ДО обновления часов для текущего события
            for (ancestor_depth, seq) in self.detect_race(execution, p, var, proc_vc) {
                if ancestor_depth == depth {
                    if !w.is_covered(&seq) {
                        w.insert(&seq);
                    }
                } else {
                    pending_races.push((ancestor_depth, seq));
                }
            }

            let new_sleep = self.update_sleep(&sleep, var, pc);
            let child_w = w.children.remove(&p).unwrap_or_default();

            // 2. Вычисляем новые векторные часы события (max(proc_vc[p], last_var_vc[var]))
            let old_proc_vc = proc_vc[p].clone();
            let old_var_vc = last_var_vc[var as usize].clone();

            let mut event_vc = old_proc_vc.clone();
            Self::merge_vc(&mut event_vc, &old_var_vc);
            event_vc[p] = depth + 1; // Фиксируем логическое время этого шага (1-based)

            // Обновляем состояние
            proc_vc[p] = event_vc.clone();
            last_var_vc[var as usize] = event_vc.clone();
            execution.push(Event {
                pid: p,
                action_idx: idx,
                var,
                vc: event_vc,
            });
            pc[p] += 1;

            let child_races = self.explore(execution, pc, proc_vc, last_var_vc, new_sleep, child_w);

            // 3. Откатываем состояние и векторные часы при выходе из рекурсии
            pc[p] -= 1;
            execution.pop();
            proc_vc[p] = old_proc_vc;
            last_var_vc[var as usize] = old_var_vc;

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
    let program = vec![
        vec![(0, 1)],         // p1: a = 1
        vec![(1, 1), (0, 2)], // p2: b = 1; a = 2
        vec![(1, 2)],         // p3: b = 2
    ];

    let num_procs = program.len();
    let num_vars = 2; // 'a' (0) и 'b' (1)

    let mut odpor = Odpor::new(program, num_vars);
    odpor.explore(
        &mut Vec::new(),
        &mut vec![0; num_procs],
        &mut vec![vec![0; num_procs]; num_procs],
        &mut vec![vec![0; num_procs]; num_vars],
        HashSet::new(),
        WakeupTree::default(),
    );

    println!("Найдено трасс: {}", odpor.executions.len());
    for ex in &odpor.executions {
        let trace: Vec<Pid> = ex.iter().map(|&(p, _)| p + 1).collect();
        println!("{:?}", trace);
    }
}
