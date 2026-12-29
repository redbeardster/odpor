use std::collections::BTreeSet;
use std::sync::Arc;

use super::runtime::{as_usize, int_value, nat, Native, Rt, Val};

type Result<T> = std::result::Result<T, String>;

fn op(name: &str, args: Vec<Val>) -> Val {
    Val::ctor(name, args)
}

fn n(v: usize) -> Val {
    nat(v)
}

fn z(v: i64) -> Val {
    int_value(v)
}

fn program(threads: Vec<Vec<Val>>, n_vars: usize, n_regs: usize, n_mutexes: usize) -> Val {
    Val::ctor(
        "program_ext",
        vec![
            n(threads.len()),
            n(n_vars),
            n(n_regs),
            n(n_mutexes),
            Val::Native(std::rc::Rc::new(Native::ProgramCode(Arc::new(threads)))),
            Val::Unit,
        ],
    )
}

fn some_payload(value: &Val) -> Result<&Val> {
    match value {
        Val::Ctor { name, args } if name == "some" && args.len() == 1 => Ok(&args[0]),
        other => Err(format!("expected some⟨…⟩, got {other:?}")),
    }
}

fn show_list(values: &[Val]) -> String {
    values
        .iter()
        .map(|v| format!("{v:?}"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn show_obs(mem: &[Val], regs: &[Vec<Val>]) -> String {
    let regs_s = regs
        .iter()
        .map(|row| format!("[{}]", show_list(row)))
        .collect::<Vec<_>>()
        .join(", ");
    format!("mem=[{}] regs=[{regs_s}]", show_list(mem))
}

fn sc_obs(
    rt: &mut Rt,
    prog: &Val,
    st: &Val,
    n_vars: usize,
    n_regs: usize,
) -> Result<(Vec<Val>, Vec<Vec<Val>>)> {
    let n_procs = as_usize(&rt.call("n_procs", &[prog.clone()])?)?;
    let mut mem = Vec::new();
    for x in 0..n_vars {
        mem.push(rt.call("mem_of", &[st.clone(), n(x)])?);
    }
    let mut regs = Vec::new();
    for p in 0..n_procs {
        let mut row = Vec::new();
        for r in 0..n_regs {
            row.push(rt.call("reg_of", &[st.clone(), n(p), n(r)])?);
        }
        regs.push(row);
    }
    Ok((mem, regs))
}

fn tso_obs(
    rt: &mut Rt,
    prog: &Val,
    st: &Val,
    n_vars: usize,
    n_regs: usize,
) -> Result<(Vec<Val>, Vec<Vec<Val>>)> {
    let n_procs = as_usize(&rt.call("n_procs", &[prog.clone()])?)?;
    let mut mem = Vec::new();
    for x in 0..n_vars {
        mem.push(rt.call("tmem_of", &[st.clone(), n(x)])?);
    }
    let mut regs = Vec::new();
    for p in 0..n_procs {
        let mut row = Vec::new();
        for r in 0..n_regs {
            row.push(rt.call("treg_of", &[st.clone(), n(p), n(r)])?);
        }
        regs.push(row);
    }
    Ok((mem, regs))
}

fn run_case(
    rt: &mut Rt,
    name: &str,
    tso: bool,
    threads: Vec<Vec<Val>>,
    n_vars: usize,
    n_regs: usize,
    n_mutexes: usize,
    fuel: usize,
    inv: &dyn Fn(&[Val], &[Vec<Val>]) -> bool,
) -> Result<()> {
    let prog = program(threads, n_vars, n_regs, n_mutexes);
    let initial = rt.call(if tso { "initial_tso_state" } else { "initial_state" }, &[])?;
    let out = rt.call(
        if tso { "tso_code_search" } else { "code_search" },
        &[n(fuel), prog.clone(), initial.clone()],
    )?;
    let traces = rt.call(if tso { "tco_traces" } else { "co_traces" }, &[out.clone()])?;
    let dead = as_usize(&rt.call(if tso { "tco_dead" } else { "co_dead" }, &[out.clone()])?)?;
    let pruned = as_usize(&rt.call(if tso { "tco_pruned" } else { "co_pruned" }, &[out.clone()])?)?;
    let Val::Seq(items) = traces else {
        return Err("traces is not a sequence".into());
    };
    let mut bugs = 0usize;
    let mut finished = BTreeSet::new();
    let mut bug_obs = BTreeSet::new();
    for trace in items.iter() {
        let end = rt.call(
            if tso { "tso_run" } else { "run" },
            &[prog.clone(), initial.clone(), trace.clone()],
        )?;
        let st = some_payload(&end)?;
        let (mem, regs) = if tso {
            tso_obs(rt, &prog, st, n_vars, n_regs)?
        } else {
            sc_obs(rt, &prog, st, n_vars, n_regs)?
        };
        let obs = show_obs(&mem, &regs);
        finished.insert(obs.clone());
        if !inv(&mem, &regs) {
            bugs += 1;
            bug_obs.insert(obs);
        }
    }
    println!(
        "CASE {name} traces={} bugs={bugs} deadlocks={dead} pruned={pruned}",
        items.len()
    );
    for obs in bug_obs {
        println!("BUG {name} {obs}");
    }
    for obs in finished {
        println!("OBS {name} {obs}");
    }
    Ok(())
}

pub fn run(rt: &mut Rt) -> Result<()> {
    let spinlock = vec![
        op("Cas", vec![n(0), z(0), z(1), n(0)]),
        op("JumpIfZero", vec![n(0), n(0)]),
        op("Read", vec![n(1), n(1)]),
        op("WriteRegAdd", vec![n(1), n(1), z(1)]),
        op("WriteConst", vec![n(0), z(0)]),
    ];
    run_case(
        rt,
        "racy_increment",
        false,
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
        &|mem, _| mem[0] == z(2),
    )?;
    run_case(
        rt,
        "mutex_increment",
        false,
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
        &|mem, _| mem[0] == z(2),
    )?;
    run_case(
        rt,
        "mutex_deadlock",
        false,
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
    run_case(
        rt,
        "unlock_requires_owner",
        false,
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
    run_case(
        rt,
        "spinlock",
        false,
        vec![spinlock.clone(), spinlock],
        2,
        2,
        0,
        20,
        &|mem, _| mem[1] == z(2),
    )?;
    run_case(
        rt,
        "store_buffering_sc",
        false,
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
        &|_, regs| !(regs[0][0] == z(0) && regs[1][0] == z(0)),
    )?;
    run_case(
        rt,
        "store_buffering_tso",
        true,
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
        &|_, regs| !(regs[0][0] == z(0) && regs[1][0] == z(0)),
    )?;
    run_case(
        rt,
        "tso_forward",
        true,
        vec![vec![
            op("WriteConst", vec![n(0), z(1)]),
            op("Read", vec![n(0), n(0)]),
        ]],
        1,
        1,
        0,
        8,
        &|_, regs| regs[0][0] == z(1),
    )?;
    run_case(
        rt,
        "tso_message",
        true,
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
        &|_, regs| !(regs[1][0] == z(1) && regs[1][1] == z(0)),
    )?;
    run_case(
        rt,
        "partial_wakeup",
        false,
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
