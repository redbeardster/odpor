use std::collections::BTreeSet;
use std::sync::Arc;

use super::eval::{as_usize, int_value, load_machine, nat, Native, Value, ZError, ZMachine};

type Result<T> = std::result::Result<T, ZError>;

fn op(name: &str, args: Vec<Value>) -> Value {
    Value::ctor(name, args)
}

fn n(v: usize) -> Value {
    nat(v)
}

fn z(v: i64) -> Value {
    int_value(v)
}

fn program(threads: Vec<Vec<Value>>, n_vars: usize, n_regs: usize, n_mutexes: usize) -> Value {
    Value::ctor(
        "program_ext",
        vec![
            n(threads.len()),
            n(n_vars),
            n(n_regs),
            n(n_mutexes),
            Value::Native(std::rc::Rc::new(Native::ProgramCode(Arc::new(threads)))),
            Value::Unit,
        ],
    )
}

fn show_obs(mem: &[Value], regs: &[Vec<Value>]) -> String {
    let mem_s = mem
        .iter()
        .map(|v| format!("{v:?}"))
        .collect::<Vec<_>>()
        .join(",");
    let regs_s = regs
        .iter()
        .map(|row| {
            row.iter()
                .map(|v| format!("{v:?}"))
                .collect::<Vec<_>>()
                .join(",")
        })
        .collect::<Vec<_>>()
        .join(";");
    format!("mem=[{mem_s}] regs=[{regs_s}]")
}

struct Stats {
    traces: usize,
    bugs: usize,
    deadlocks: usize,
    pruned: usize,
    bug_obs: BTreeSet<String>,
    finished_obs: BTreeSet<String>,
}

impl Stats {
    fn new() -> Self {
        Self {
            traces: 0,
            bugs: 0,
            deadlocks: 0,
            pruned: 0,
            bug_obs: BTreeSet::new(),
            finished_obs: BTreeSet::new(),
        }
    }
}

fn is_none(value: &Value) -> bool {
    matches!(value, Value::None)
}

fn some_payload(value: &Value) -> Result<&Value> {
    match value {
        Value::Ctor { name, args } if name == "some" && args.len() == 1 => Ok(&args[0]),
        other => Err(ZError(format!("expected some⟨…⟩, got {other:?}"))),
    }
}

fn sc_obs(
    machine: &mut ZMachine,
    prog: &Value,
    st: &Value,
    n_vars: usize,
    n_regs: usize,
) -> Result<(Vec<Value>, Vec<Vec<Value>>)> {
    let n_procs = as_usize(&machine.call("n_procs", &[prog.clone()])?)?;
    let mut mem = Vec::new();
    for x in 0..n_vars {
        mem.push(machine.call("mem_of", &[st.clone(), n(x)])?);
    }
    let mut regs = Vec::new();
    for p in 0..n_procs {
        let mut row = Vec::new();
        for r in 0..n_regs {
            row.push(machine.call("reg_of", &[st.clone(), n(p), n(r)])?);
        }
        regs.push(row);
    }
    Ok((mem, regs))
}

fn tso_obs(
    machine: &mut ZMachine,
    prog: &Value,
    st: &Value,
    n_vars: usize,
    n_regs: usize,
) -> Result<(Vec<Value>, Vec<Vec<Value>>)> {
    let n_procs = as_usize(&machine.call("n_procs", &[prog.clone()])?)?;
    let mut mem = Vec::new();
    for x in 0..n_vars {
        mem.push(machine.call("tmem_of", &[st.clone(), n(x)])?);
    }
    let mut regs = Vec::new();
    for p in 0..n_procs {
        let mut row = Vec::new();
        for r in 0..n_regs {
            row.push(machine.call("treg_of", &[st.clone(), n(p), n(r)])?);
        }
        regs.push(row);
    }
    Ok((mem, regs))
}

fn sc_finished(machine: &mut ZMachine, prog: &Value, st: &Value) -> Result<bool> {
    let n_procs = as_usize(&machine.call("n_procs", &[prog.clone()])?)?;
    for p in 0..n_procs {
        let pc = as_usize(&machine.call("pc_of", &[st.clone(), n(p)])?)?;
        let code = machine.call("code", &[prog.clone(), n(p)])?;
        let Value::Seq(ops) = code else {
            return Err(ZError("code is not a sequence".into()));
        };
        if pc != ops.len() {
            return Ok(false);
        }
    }
    Ok(true)
}

fn sc_terminal(machine: &mut ZMachine, prog: &Value, st: &Value) -> Result<bool> {
    let n_procs = as_usize(&machine.call("n_procs", &[prog.clone()])?)?;
    for p in 0..n_procs {
        if machine.call("enabled", &[prog.clone(), n(p), st.clone()])? == Value::Bool(true) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn tso_finished(machine: &mut ZMachine, prog: &Value, st: &Value) -> Result<bool> {
    let n_procs = as_usize(&machine.call("n_procs", &[prog.clone()])?)?;
    for p in 0..n_procs {
        let pc = as_usize(&machine.call("tpc_of", &[st.clone(), n(p)])?)?;
        let code = machine.call("code", &[prog.clone(), n(p)])?;
        let Value::Seq(ops) = code else {
            return Err(ZError("code is not a sequence".into()));
        };
        if pc != ops.len() {
            return Ok(false);
        }
        match machine.call("tbuf_of", &[st.clone(), n(p)])? {
            Value::Seq(buf) if buf.is_empty() => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn tso_terminal(machine: &mut ZMachine, prog: &Value, st: &Value) -> Result<bool> {
    let n_procs = as_usize(&machine.call("n_procs", &[prog.clone()])?)?;
    for p in 0..n_procs {
        if machine.call(
            "tso_enabled",
            &[prog.clone(), op("AProc", vec![n(p)]), st.clone()],
        )? == Value::Bool(true)
        {
            return Ok(false);
        }
        if machine.call(
            "tso_enabled",
            &[prog.clone(), op("AFlush", vec![n(p)]), st.clone()],
        )? == Value::Bool(true)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn explore_sc(
    machine: &mut ZMachine,
    stats: &mut Stats,
    fuel: usize,
    prog: &Value,
    st: &Value,
    n_vars: usize,
    n_regs: usize,
    inv: &dyn Fn(&[Value], &[Vec<Value>]) -> bool,
) -> Result<()> {
    if sc_terminal(machine, prog, st)? {
        if sc_finished(machine, prog, st)? {
            stats.traces += 1;
            let (mem, regs) = sc_obs(machine, prog, st, n_vars, n_regs)?;
            let obs = show_obs(&mem, &regs);
            stats.finished_obs.insert(obs.clone());
            if !inv(&mem, &regs) {
                stats.bugs += 1;
                stats.bug_obs.insert(obs);
            }
        } else {
            stats.deadlocks += 1;
        }
        return Ok(());
    }
    if fuel == 0 {
        stats.pruned += 1;
        return Ok(());
    }
    let n_procs = as_usize(&machine.call("n_procs", &[prog.clone()])?)?;
    for p in 0..n_procs {
        let nxt = machine.call("step", &[prog.clone(), n(p), st.clone()])?;
        if !is_none(&nxt) {
            explore_sc(
                machine,
                stats,
                fuel - 1,
                prog,
                some_payload(&nxt)?,
                n_vars,
                n_regs,
                inv,
            )?;
        }
    }
    Ok(())
}

fn explore_tso(
    machine: &mut ZMachine,
    stats: &mut Stats,
    fuel: usize,
    prog: &Value,
    st: &Value,
    n_vars: usize,
    n_regs: usize,
    inv: &dyn Fn(&[Value], &[Vec<Value>]) -> bool,
) -> Result<()> {
    if tso_terminal(machine, prog, st)? {
        if tso_finished(machine, prog, st)? {
            stats.traces += 1;
            let (mem, regs) = tso_obs(machine, prog, st, n_vars, n_regs)?;
            let obs = show_obs(&mem, &regs);
            stats.finished_obs.insert(obs.clone());
            if !inv(&mem, &regs) {
                stats.bugs += 1;
                stats.bug_obs.insert(obs);
            }
        } else {
            stats.deadlocks += 1;
        }
        return Ok(());
    }
    if fuel == 0 {
        stats.pruned += 1;
        return Ok(());
    }
    let n_procs = as_usize(&machine.call("n_procs", &[prog.clone()])?)?;
    for p in 0..n_procs {
        for actor in [op("AProc", vec![n(p)]), op("AFlush", vec![n(p)])] {
            let nxt = machine.call("tso_step", &[prog.clone(), actor, st.clone()])?;
            if !is_none(&nxt) {
                explore_tso(
                    machine,
                    stats,
                    fuel - 1,
                    prog,
                    some_payload(&nxt)?,
                    n_vars,
                    n_regs,
                    inv,
                )?;
            }
        }
    }
    Ok(())
}

fn print_case(name: &str, stats: &Stats) {
    println!(
        "CASE {name} traces={} bugs={} deadlocks={} pruned={}",
        stats.traces, stats.bugs, stats.deadlocks, stats.pruned
    );
    for obs in &stats.bug_obs {
        println!("BUG {name} {obs}");
    }
    for obs in &stats.finished_obs {
        println!("OBS {name} {obs}");
    }
}

fn run_sc(
    machine: &mut ZMachine,
    name: &str,
    threads: Vec<Vec<Value>>,
    n_vars: usize,
    n_regs: usize,
    n_mutexes: usize,
    fuel: usize,
    inv: &dyn Fn(&[Value], &[Vec<Value>]) -> bool,
) -> Result<()> {
    let prog = program(threads, n_vars, n_regs, n_mutexes);
    let mut stats = Stats::new();
    let initial = machine.call("initial_state", &[])?;
    explore_sc(
        machine, &mut stats, fuel, &prog, &initial, n_vars, n_regs, inv,
    )?;
    print_case(name, &stats);
    Ok(())
}

fn run_tso(
    machine: &mut ZMachine,
    name: &str,
    threads: Vec<Vec<Value>>,
    n_vars: usize,
    n_regs: usize,
    n_mutexes: usize,
    fuel: usize,
    inv: &dyn Fn(&[Value], &[Vec<Value>]) -> bool,
) -> Result<()> {
    let prog = program(threads, n_vars, n_regs, n_mutexes);
    let mut stats = Stats::new();
    let initial = machine.call("initial_tso_state", &[])?;
    explore_tso(
        machine, &mut stats, fuel, &prog, &initial, n_vars, n_regs, inv,
    )?;
    print_case(name, &stats);
    Ok(())
}

fn int_eq(value: &Value, n: i64) -> bool {
    value == &z(n)
}

pub fn run() -> Result<()> {
    let mut machine = load_machine()?;
    let spinlock = vec![
        op("Cas", vec![n(0), z(0), z(1), n(0)]),
        op("JumpIfZero", vec![n(0), n(0)]),
        op("Read", vec![n(1), n(1)]),
        op("WriteRegAdd", vec![n(1), n(1), z(1)]),
        op("WriteConst", vec![n(0), z(0)]),
    ];
    run_sc(
        &mut machine,
        "racy_increment",
        vec![
            vec![
                op("Read", vec![n(0), n(0)]),
                op("WriteRegAdd", vec![n(0), n(0), z(1)]),
            ],
            vec![
                op("Read", vec![n(0), n(0)]),
                op("WriteRegAdd", vec![n(0), n(0), z(1)]),
            ],
        ],
        1,
        1,
        0,
        8,
        &|mem, _| int_eq(&mem[0], 2),
    )?;
    run_sc(
        &mut machine,
        "mutex_increment",
        vec![
            vec![
                op("Lock", vec![n(0)]),
                op("Read", vec![n(0), n(0)]),
                op("WriteRegAdd", vec![n(0), n(0), z(1)]),
                op("Unlock", vec![n(0)]),
            ],
            vec![
                op("Lock", vec![n(0)]),
                op("Read", vec![n(0), n(0)]),
                op("WriteRegAdd", vec![n(0), n(0), z(1)]),
                op("Unlock", vec![n(0)]),
            ],
        ],
        1,
        1,
        1,
        16,
        &|mem, _| int_eq(&mem[0], 2),
    )?;
    run_sc(
        &mut machine,
        "mutex_deadlock",
        vec![
            vec![
                op("Lock", vec![n(0)]),
                op("Lock", vec![n(1)]),
                op("Unlock", vec![n(1)]),
                op("Unlock", vec![n(0)]),
            ],
            vec![
                op("Lock", vec![n(1)]),
                op("Lock", vec![n(0)]),
                op("Unlock", vec![n(0)]),
                op("Unlock", vec![n(1)]),
            ],
        ],
        0,
        0,
        2,
        16,
        &|_, _| true,
    )?;
    run_sc(
        &mut machine,
        "unlock_requires_owner",
        vec![
            vec![op("Lock", vec![n(0)]), op("Unlock", vec![n(0)])],
            vec![op("Unlock", vec![n(0)])],
        ],
        0,
        0,
        1,
        8,
        &|_, _| true,
    )?;
    run_sc(
        &mut machine,
        "spinlock",
        vec![spinlock.clone(), spinlock],
        2,
        2,
        0,
        20,
        &|mem, _| int_eq(&mem[1], 2),
    )?;
    run_sc(
        &mut machine,
        "store_buffering_sc",
        vec![
            vec![
                op("WriteConst", vec![n(0), z(1)]),
                op("Read", vec![n(1), n(0)]),
            ],
            vec![
                op("WriteConst", vec![n(1), z(1)]),
                op("Read", vec![n(0), n(0)]),
            ],
        ],
        2,
        1,
        0,
        8,
        &|_, regs| !(int_eq(&regs[0][0], 0) && int_eq(&regs[1][0], 0)),
    )?;
    run_tso(
        &mut machine,
        "store_buffering_tso",
        vec![
            vec![
                op("WriteConst", vec![n(0), z(1)]),
                op("Read", vec![n(1), n(0)]),
            ],
            vec![
                op("WriteConst", vec![n(1), z(1)]),
                op("Read", vec![n(0), n(0)]),
            ],
        ],
        2,
        1,
        0,
        20,
        &|_, regs| !(int_eq(&regs[0][0], 0) && int_eq(&regs[1][0], 0)),
    )?;
    run_tso(
        &mut machine,
        "tso_forward",
        vec![vec![
            op("WriteConst", vec![n(0), z(1)]),
            op("Read", vec![n(0), n(0)]),
        ]],
        1,
        1,
        0,
        8,
        &|_, regs| int_eq(&regs[0][0], 1),
    )?;
    run_tso(
        &mut machine,
        "tso_message",
        vec![
            vec![
                op("WriteConst", vec![n(0), z(1)]),
                op("WriteConst", vec![n(1), z(1)]),
            ],
            vec![op("Read", vec![n(1), n(0)]), op("Read", vec![n(0), n(1)])],
        ],
        2,
        2,
        0,
        16,
        &|_, regs| !(int_eq(&regs[1][0], 1) && int_eq(&regs[1][1], 0)),
    )?;
    run_sc(
        &mut machine,
        "partial_wakeup",
        vec![
            vec![
                op("WriteConst", vec![n(0), z(1)]),
                op("Read", vec![n(0), n(0)]),
                op("WriteConst", vec![n(1), z(1)]),
            ],
            vec![
                op("WriteConst", vec![n(1), z(1)]),
                op("Read", vec![n(1), n(0)]),
                op("Read", vec![n(0), n(1)]),
            ],
            vec![
                op("WriteConst", vec![n(1), z(1)]),
                op("WriteConst", vec![n(0), z(1)]),
                op("Read", vec![n(1), n(0)]),
            ],
        ],
        2,
        2,
        0,
        16,
        &|_, _| true,
    )?;
    Ok(())
}
