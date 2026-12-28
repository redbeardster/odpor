//! Executable transcription of the formal checker loop.
//! Sequential consistency follows `checker_explore`.
//! TSO follows `tso_checker_explore`.

use super::{MemoryModel, Op, Val};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
enum Tree {
    Leaf,
    Node(BTreeMap<usize, Tree>),
}

impl Tree {
    fn empty() -> Self {
        Tree::Node(BTreeMap::new())
    }

    fn is_root(&self, actor: usize) -> bool {
        match self {
            Tree::Leaf => true,
            Tree::Node(children) => children.contains_key(&actor),
        }
    }

    fn child(&self, actor: usize) -> Tree {
        match self {
            Tree::Leaf => Tree::Leaf,
            Tree::Node(children) => children.get(&actor).cloned().unwrap_or_else(Tree::empty),
        }
    }

    fn remove_sleeping(&self, sleep: &BTreeSet<usize>) -> Tree {
        match self {
            Tree::Leaf => Tree::Leaf,
            Tree::Node(children) => Tree::Node(
                children
                    .iter()
                    .filter(|(actor, _)| !sleep.contains(actor))
                    .map(|(actor, child)| (*actor, child.clone()))
                    .collect(),
            ),
        }
    }

    fn insert(&self, seq: &[usize]) -> Tree {
        match self {
            Tree::Leaf => Tree::Leaf,
            Tree::Node(children) => {
                let Some((&first, rest)) = seq.split_first() else {
                    return Tree::Leaf;
                };
                let mut next = children.clone();
                let child = next.get(&first).cloned().unwrap_or_else(Tree::empty);
                next.insert(first, child.insert(rest));
                Tree::Node(next)
            }
        }
    }

    fn seed(&self, actors: &[usize]) -> Tree {
        actors.iter().fold(self.clone(), |tree, actor| tree.insert(&[*actor]))
    }
}

#[derive(Clone)]
struct Event {
    actor: usize,
    op: Option<Op>,
    local: bool,
    resource: Option<usize>,
    write: bool,
    time: usize,
    vc: Vec<usize>,
}

#[derive(Clone)]
struct Clocks {
    proc: Vec<Vec<usize>>,
    write: Vec<Vec<usize>>,
    read: Vec<Vec<usize>>,
}

impl Clocks {
    fn zero(actors: usize, resources: usize) -> Self {
        Self {
            proc: vec![vec![0; actors]; actors],
            write: vec![vec![0; actors]; resources],
            read: vec![vec![0; actors]; resources],
        }
    }
}

#[derive(Clone)]
struct State {
    pc: Vec<usize>,
    mem: Vec<Val>,
    regs: Vec<Vec<Val>>,
    owner: Vec<Option<usize>>,
    buf: Vec<Vec<(usize, Val)>>,
}

pub struct Program {
    pub model: MemoryModel,
    pub code: Vec<Vec<Op>>,
    pub vars: usize,
    pub regs: usize,
    pub mutexes: usize,
    pub fuel: usize,
}

pub struct Outcome {
    pub traces: BTreeSet<Vec<usize>>,
    pub observations: BTreeSet<(Vec<Val>, Vec<Vec<Val>>)>,
    pub deadlocks: usize,
    pub pruned: usize,
    pub log: Vec<String>,
}

struct Search<'a> {
    prog: &'a Program,
    log: Vec<String>,
    traces: BTreeSet<Vec<usize>>,
    observations: BTreeSet<(Vec<Val>, Vec<Vec<Val>>)>,
    deadlocks: usize,
    pruned: usize,
    record_log: bool,
}

impl Program {
    fn procs(&self) -> usize {
        self.code.len()
    }

    fn actors(&self) -> usize {
        if self.model == MemoryModel::Tso {
            self.procs() * 2
        } else {
            self.procs()
        }
    }

    fn resources(&self) -> usize {
        self.vars + self.mutexes
    }

    fn actor_order(&self) -> Vec<usize> {
        let mut order: Vec<usize> = (0..self.procs()).collect();
        if self.model == MemoryModel::Tso {
            order.extend(self.procs()..self.actors());
        }
        order
    }

    fn initial(&self) -> State {
        State {
            pc: vec![0; self.procs()],
            mem: vec![Val::from(0); self.vars],
            regs: vec![vec![Val::from(0); self.regs]; self.procs()],
            owner: vec![None; self.mutexes],
            buf: vec![Vec::new(); self.procs()],
        }
    }
}

fn merge(target: &mut [usize], other: &[usize]) {
    for (slot, value) in target.iter_mut().zip(other.iter()) {
        if *value > *slot {
            *slot = *value;
        }
    }
}

fn resource_index(prog: &Program, op: &Op) -> Option<usize> {
    match op {
        Op::Read { var, .. } | Op::WriteConst { var, .. } | Op::WriteRegAdd { var, .. } | Op::Cas { var, .. } => {
            Some(*var)
        }
        Op::Lock { mutex } | Op::Unlock { mutex } => Some(prog.vars + *mutex),
        Op::JumpIfZero { .. } | Op::Fence => None,
    }
}

fn is_write(op: &Op) -> bool {
    matches!(
        op,
        Op::WriteConst { .. } | Op::WriteRegAdd { .. } | Op::Cas { .. } | Op::Lock { .. } | Op::Unlock { .. }
    )
}

fn conflict(a: &Op, b: &Op) -> bool {
    match (resource_index_raw(a), resource_index_raw(b)) {
        (Some(left), Some(right)) if left == right => is_write(a) || is_write(b),
        _ => false,
    }
}

fn resource_index_raw(op: &Op) -> Option<(u8, usize)> {
    match op {
        Op::Read { var, .. } | Op::WriteConst { var, .. } | Op::WriteRegAdd { var, .. } | Op::Cas { var, .. } => {
            Some((0, *var))
        }
        Op::Lock { mutex } | Op::Unlock { mutex } => Some((1, *mutex)),
        Op::JumpIfZero { .. } | Op::Fence => None,
    }
}

fn latest_buf(buf: &[(usize, Val)], var: usize) -> Option<&Val> {
    buf.iter().rev().find(|(item, _)| *item == var).map(|(_, val)| val)
}

fn enabled(prog: &Program, state: &State, actor: usize) -> bool {
    if prog.model == MemoryModel::Tso && actor >= prog.procs() {
        let owner = actor - prog.procs();
        return owner < prog.procs() && !state.buf[owner].is_empty();
    }
    if actor >= prog.procs() {
        return false;
    }
    let Some(op) = prog.code[actor].get(state.pc[actor]) else {
        return false;
    };
    match op {
        Op::Lock { mutex } => {
            state.owner[*mutex].is_none()
                && (prog.model != MemoryModel::Tso || state.buf[actor].is_empty())
        }
        Op::Unlock { mutex } => state.owner[*mutex] == Some(actor),
        Op::Cas { .. } | Op::Fence if prog.model == MemoryModel::Tso => state.buf[actor].is_empty(),
        _ => true,
    }
}

fn terminal(prog: &Program, state: &State) -> bool {
    (0..prog.actors()).all(|actor| !enabled(prog, state, actor))
}

fn finished(prog: &Program, state: &State) -> bool {
    (0..prog.procs()).all(|pid| state.pc[pid] == prog.code[pid].len())
        && state.buf.iter().all(Vec::is_empty)
}

fn step_op(prog: &Program, state: &State, actor: usize) -> Option<Op> {
    if actor < prog.procs() {
        prog.code[actor].get(state.pc[actor]).cloned()
    } else {
        None
    }
}

fn local_step(prog: &Program, state: &State, actor: usize) -> bool {
    if prog.model != MemoryModel::Tso || actor >= prog.procs() {
        return false;
    }
    match prog.code[actor].get(state.pc[actor]) {
        Some(Op::Read { var, .. }) => latest_buf(&state.buf[actor], *var).is_some(),
        _ => false,
    }
}

fn step_resource(prog: &Program, state: &State, actor: usize) -> Option<usize> {
    if prog.model != MemoryModel::Tso {
        return step_op(prog, state, actor).and_then(|op| resource_index(prog, &op));
    }
    if local_step(prog, state, actor) {
        return None;
    }
    if actor >= prog.procs() {
        let owner = actor - prog.procs();
        return state.buf[owner].first().map(|(var, _)| *var);
    }
    match prog.code[actor].get(state.pc[actor]) {
        Some(Op::WriteConst { .. } | Op::WriteRegAdd { .. } | Op::JumpIfZero { .. } | Op::Fence) => None,
        Some(op) => resource_index(prog, op),
        None => None,
    }
}

fn step_write(prog: &Program, state: &State, actor: usize) -> bool {
    if prog.model != MemoryModel::Tso {
        return step_op(prog, state, actor).is_some_and(|op| is_write(&op));
    }
    if step_resource(prog, state, actor).is_none() {
        return false;
    }
    if actor >= prog.procs() {
        return true;
    }
    matches!(
        prog.code[actor].get(state.pc[actor]),
        Some(Op::Cas { .. } | Op::Lock { .. } | Op::Unlock { .. })
    )
}

fn exec(prog: &Program, state: &State, actor: usize) -> State {
    let mut next = state.clone();
    if prog.model == MemoryModel::Tso && actor >= prog.procs() {
        let owner = actor - prog.procs();
        let (var, val) = next.buf[owner].remove(0);
        next.mem[var] = val;
        return next;
    }
    let op = prog.code[actor][state.pc[actor]].clone();
    next.pc[actor] += 1;
    match op {
        Op::Read { var, reg } => {
            next.regs[actor][reg] = if prog.model == MemoryModel::Tso {
                latest_buf(&state.buf[actor], var)
                    .cloned()
                    .unwrap_or_else(|| state.mem[var].clone())
            } else {
                state.mem[var].clone()
            };
        }
        Op::WriteConst { var, val } => {
            if prog.model == MemoryModel::Tso {
                next.buf[actor].push((var, val));
            } else {
                next.mem[var] = val;
            }
        }
        Op::WriteRegAdd { var, reg, delta } => {
            let value = &state.regs[actor][reg] + delta;
            if prog.model == MemoryModel::Tso {
                next.buf[actor].push((var, value));
            } else {
                next.mem[var] = value;
            }
        }
        Op::Cas {
            var,
            expected,
            new_val,
            success_reg,
        } => {
            if state.mem[var] == expected {
                next.mem[var] = new_val;
                next.regs[actor][success_reg] = Val::from(1);
            } else {
                next.regs[actor][success_reg] = Val::from(0);
            }
        }
        Op::Lock { mutex } => next.owner[mutex] = Some(actor),
        Op::Unlock { mutex } => next.owner[mutex] = None,
        Op::JumpIfZero { reg, target_pc } => {
            if state.regs[actor][reg] == Val::from(0) {
                next.pc[actor] = target_pc;
            }
        }
        Op::Fence => {}
    }
    next
}

fn clock_step(prog: &Program, state: &State, actor: usize, time: usize, clocks: &Clocks) -> (Clocks, Vec<usize>) {
    let mut next = clocks.clone();
    let mut vc = clocks.proc[actor].clone();
    if prog.model == MemoryModel::Tso && actor >= prog.procs() {
        merge(&mut vc, &clocks.proc[actor - prog.procs()]);
    }
    let resource = step_resource(prog, state, actor);
    if let Some(index) = resource {
        merge(&mut vc, &clocks.write[index]);
        if step_write(prog, state, actor) {
            merge(&mut vc, &clocks.read[index]);
        }
    }
    vc[actor] = time;
    next.proc[actor] = vc.clone();
    if let Some(index) = resource {
        if step_write(prog, state, actor) {
            next.write[index] = vc.clone();
            next.read[index].fill(0);
        } else {
            merge(&mut next.read[index], &vc);
        }
    }
    (next, vc)
}

fn sees(prog: &Program, events: &[Event], later: usize, earlier: usize) -> bool {
    if !(earlier < later && later < events.len()) {
        return false;
    }
    let rank = events[earlier].actor;
    let _ = prog;
    events[later].vc[rank] >= events[earlier].time
}

fn event_conflict(left: &Event, right: &Event) -> bool {
    left.actor != right.actor
        && !left.local
        && !right.local
        && left.resource.is_some()
        && left.resource == right.resource
        && (left.write || right.write)
}

fn step_conflict(prog: &Program, state: &State, event: &Event, actor: usize) -> bool {
    if prog.model != MemoryModel::Tso {
        let Some(op) = step_op(prog, state, actor) else {
            return false;
        };
        let Some(prev) = event.op.as_ref() else {
            return false;
        };
        return event.actor != actor && conflict(prev, &op);
    }
    event.actor != actor
        && !event.local
        && !local_step(prog, state, actor)
        && event.resource.is_some()
        && event.resource == step_resource(prog, state, actor)
        && (event.write || step_write(prog, state, actor))
}

fn clock_race_items(prog: &Program, state: &State, events: &[Event], actor: usize) -> Vec<(usize, Vec<usize>)> {
    let mut found = Vec::new();
    for i in 0..events.len() {
        if !step_conflict(prog, state, &events[i], actor) {
            continue;
        }
        let closed = (i + 1..events.len()).any(|k| {
            let conflict = if prog.model == MemoryModel::Tso {
                event_conflict(&events[i], &events[k])
            } else {
                match (events[i].op.as_ref(), events[k].op.as_ref()) {
                    (Some(left), Some(right)) => conflict(left, right),
                    _ => false,
                }
            };
            conflict && sees(prog, events, k, i)
        });
        if closed {
            continue;
        }
        let seen_by_actor = (i + 1..events.len()).any(|m| events[m].actor == actor && sees(prog, events, m, i));
        if seen_by_actor {
            continue;
        }
        let mut seq: Vec<usize> = (i + 1..events.len())
            .filter(|k| !sees(prog, events, *k, i))
            .map(|k| events[k].actor)
            .collect();
        seq.push(actor);
        found.push((i, seq));
    }
    found
}

fn has_action(prog: &Program, state: &State, actor: usize) -> bool {
    if actor < prog.procs() {
        state.pc[actor] < prog.code[actor].len()
    } else {
        prog.model == MemoryModel::Tso && !state.buf[actor - prog.procs()].is_empty()
    }
}

fn tso_local_actor(prog: &Program, state: &State, actor: usize) -> bool {
    if actor >= prog.procs() {
        return false;
    }
    match prog.code[actor].get(state.pc[actor]) {
        Some(Op::Read { var, .. }) => latest_buf(&state.buf[actor], *var).is_some(),
        Some(Op::WriteConst { .. } | Op::WriteRegAdd { .. } | Op::JumpIfZero { .. } | Op::Fence) => true,
        _ => false,
    }
}

fn tso_actor_resource(prog: &Program, state: &State, actor: usize) -> Option<(u8, usize)> {
    if actor >= prog.procs() {
        return state.buf[actor - prog.procs()]
            .first()
            .map(|(var, _)| (0, *var));
    }
    prog.code[actor]
        .get(state.pc[actor])
        .and_then(resource_index_raw)
}

fn tso_actor_write(prog: &Program, state: &State, actor: usize) -> bool {
    if actor >= prog.procs() {
        return true;
    }
    prog.code[actor]
        .get(state.pc[actor])
        .is_some_and(|op| matches!(op, Op::Cas { .. } | Op::Lock { .. } | Op::Unlock { .. }))
}

fn tso_conflict(prog: &Program, state: &State, left: usize, right: usize) -> bool {
    left != right
        && !tso_local_actor(prog, state, left)
        && !tso_local_actor(prog, state, right)
        && tso_actor_resource(prog, state, left).is_some()
        && tso_actor_resource(prog, state, left) == tso_actor_resource(prog, state, right)
        && (tso_actor_write(prog, state, left) || tso_actor_write(prog, state, right))
}

fn sleep_update(prog: &Program, state: &State, actor: usize, sleep: &BTreeSet<usize>) -> BTreeSet<usize> {
    sleep
        .iter()
        .copied()
        .filter(|other| {
            if prog.model != MemoryModel::Tso {
                let Some(op) = step_op(prog, state, actor) else {
                    return true;
                };
                match step_op(prog, state, *other) {
                    None => true,
                    Some(next) => !conflict(&next, &op),
                }
            } else if !has_action(prog, state, *other) {
                true
            } else if *other == actor {
                false
            } else {
                !tso_conflict(prog, state, *other, actor)
            }
        })
        .collect()
}

fn insert_races(depth: usize, races: &[(usize, Vec<usize>)], tree: &Tree) -> Tree {
    races.iter().fold(tree.clone(), |tree, (at, seq)| {
        if *at == depth {
            tree.insert(seq)
        } else {
            tree
        }
    })
}

impl Search<'_> {
    fn note(&mut self, line: String) {
        if self.record_log {
            self.log.push(line);
        }
    }

    fn explore(
        &mut self,
        fuel: usize,
        state: &State,
        sleep: &BTreeSet<usize>,
        tree: &Tree,
        events: &[Event],
        clocks: &Clocks,
        path: &mut Vec<usize>,
    ) -> Vec<(usize, Vec<usize>)> {
        if terminal(self.prog, state) {
            if finished(self.prog, state) {
                self.traces.insert(path.clone());
                self.observations
                    .insert((state.mem.clone(), state.regs.clone()));
                self.note(format!("DONE finish path={path:?}"));
            } else {
                self.deadlocks += 1;
                self.note(format!("DONE deadlock path={path:?}"));
            }
            return Vec::new();
        }
        if fuel == 0 {
            self.pruned += 1;
            self.note(format!("DONE prune path={path:?}"));
            return Vec::new();
        }
        let awake: Vec<usize> = self
            .prog
            .actor_order()
            .into_iter()
            .filter(|actor| enabled(self.prog, state, *actor) && !sleep.contains(actor))
            .collect();
        if awake.is_empty() {
            self.note(format!("DONE sleep path={path:?}"));
            return Vec::new();
        }
        let ready = tree.remove_sleeping(sleep).seed(&awake);
        let roots: Vec<usize> = self
            .prog
            .actor_order()
            .into_iter()
            .filter(|actor| ready.is_root(*actor) && enabled(self.prog, state, *actor) && !sleep.contains(actor))
            .collect();
        self.note(format!(
            "ENTER depth={} roots={} sleep={}",
            path.len(),
            join(&roots),
            join(&sleep.iter().copied().collect::<Vec<_>>())
        ));
        self.walk(fuel - 1, state, sleep, &ready, events, clocks, path, &BTreeSet::new())
    }

    fn walk(
        &mut self,
        fuel: usize,
        state: &State,
        sleep: &BTreeSet<usize>,
        tree: &Tree,
        events: &[Event],
        clocks: &Clocks,
        path: &mut Vec<usize>,
        done: &BTreeSet<usize>,
    ) -> Vec<(usize, Vec<usize>)> {
        let Some(actor) = self.prog.actor_order().into_iter().find(|actor| {
            !done.contains(actor)
                && enabled(self.prog, state, *actor)
                && !sleep.contains(actor)
                && tree.is_root(*actor)
        }) else {
            return Vec::new();
        };
        self.note(format!("PICK actor={actor}"));
        let races = clock_race_items(self.prog, state, events, actor);
        self.note(format!("RACE actor={actor} items={}", races.len()));
        let with_races = insert_races(events.len(), &races, tree);
        let time = events.len() + 1;
        let (child_clocks, vc) = clock_step(self.prog, state, actor, time, clocks);
        let mut child_events = events.to_vec();
        child_events.push(Event {
            actor,
            op: step_op(self.prog, state, actor),
            local: local_step(self.prog, state, actor),
            resource: step_resource(self.prog, state, actor),
            write: step_write(self.prog, state, actor),
            time,
            vc,
        });
        let child_state = exec(self.prog, state, actor);
        let child_sleep = sleep_update(self.prog, state, actor, sleep);
        self.note(format!("STEP actor={actor}"));
        path.push(actor);
        let child_races = self.explore(
            fuel,
            &child_state,
            &child_sleep,
            &with_races.child(actor),
            &child_events,
            &child_clocks,
            path,
        );
        path.pop();
        self.note(format!("UNDO actor={actor}"));
        let depth = events.len();
        let here: Vec<(usize, Vec<usize>)> = child_races
            .iter()
            .filter(|(at, _)| *at == depth)
            .cloned()
            .collect();
        let up: Vec<(usize, Vec<usize>)> = child_races
            .into_iter()
            .filter(|(at, _)| *at != depth)
            .collect();
        let next_tree = insert_races(depth, &here, &with_races);
        let mut next_sleep = sleep.clone();
        next_sleep.insert(actor);
        let mut next_done = done.clone();
        next_done.insert(actor);
        let mut found = races;
        found.extend(up);
        found.extend(self.walk(
            fuel,
            state,
            &next_sleep,
            &next_tree,
            events,
            clocks,
            path,
            &next_done,
        ));
        found
    }
}

fn join(items: &[usize]) -> String {
    items
        .iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

pub fn run(prog: &Program, record_log: bool) -> Outcome {
    let state = prog.initial();
    let clocks = Clocks::zero(prog.actors(), prog.resources());
    let mut search = Search {
        prog,
        log: Vec::new(),
        traces: BTreeSet::new(),
        observations: BTreeSet::new(),
        deadlocks: 0,
        pruned: 0,
        record_log,
    };
    let _ = search.explore(
        prog.fuel,
        &state,
        &BTreeSet::new(),
        &Tree::Leaf,
        &[],
        &clocks,
        &mut Vec::new(),
    );
    Outcome {
        traces: search.traces,
        observations: search.observations,
        deadlocks: search.deadlocks,
        pruned: search.pruned,
        log: search.log,
    }
}
