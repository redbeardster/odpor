use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use super::compare::{cases, observations};
use super::eval::ZError;

type Result<T> = std::result::Result<T, ZError>;

fn mem_values(line: &str) -> Vec<String> {
    let Some(start) = line.find("mem=[") else {
        return Vec::new();
    };
    let rest = &line[start + 5..];
    let Some(end) = rest.find(']') else {
        return Vec::new();
    };
    rest[..end]
        .split(',')
        .map(str::trim)
        .filter(|part| !part.is_empty())
        .map(str::to_string)
        .collect()
}

fn obs_lines(path: &Path) -> Result<BTreeMap<String, Vec<String>>> {
    let text = fs::read_to_string(path).map_err(|e| ZError(format!("{}: {e}", path.display())))?;
    let mut found: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("OBS ") {
            let name = rest.split_whitespace().next().unwrap_or("").to_string();
            found.entry(name).or_default().push(line.to_string());
        }
    }
    Ok(found)
}

fn present(cases: &BTreeMap<String, BTreeMap<String, String>>, name: &str, key: &str) -> bool {
    cases
        .get(name)
        .and_then(|fields| fields.get(key))
        .map(|value| value != "0")
        .unwrap_or(false)
}

fn check_named(label: &str, theorem: &str, ok: bool, failed: &mut bool) {
    if ok {
        println!("HOLDS {label} [{theorem}]");
    } else {
        *failed = true;
        println!("FAIL {label} [{theorem}]");
    }
}

pub fn cover(rust_path: &Path, exhaustive_path: &Path) -> Result<i32> {
    let rust_obs = observations(rust_path)?;
    let exhaustive_obs = observations(exhaustive_path)?;
    let rust_cases = cases(rust_path)?;
    let exhaustive_cases = cases(exhaustive_path)?;
    let rust_lines = obs_lines(rust_path)?;
    let exhaustive_lines = obs_lines(exhaustive_path)?;
    let mut names: BTreeSet<String> = BTreeSet::new();
    names.extend(rust_obs.keys().cloned());
    names.extend(exhaustive_obs.keys().cloned());
    names.extend(rust_cases.keys().cloned());
    names.extend(exhaustive_cases.keys().cloned());

    let mut failed = false;
    for name in &names {
        let left = rust_obs.get(name).cloned().unwrap_or_default();
        let right = exhaustive_obs.get(name).cloned().unwrap_or_default();
        if left == right {
            println!(
                "COVER {name} observations={} rust_traces={} exhaustive_traces={}",
                left.len(),
                rust_cases
                    .get(name)
                    .and_then(|fields| fields.get("traces"))
                    .map(String::as_str)
                    .unwrap_or("?"),
                exhaustive_cases
                    .get(name)
                    .and_then(|fields| fields.get("traces"))
                    .map(String::as_str)
                    .unwrap_or("?"),
            );
        } else {
            failed = true;
            println!("MISS {name}");
            println!(
                "  only rust: {:?}",
                left.difference(&right).cloned().collect::<Vec<_>>()
            );
            println!(
                "  only exhaustive: {:?}",
                right.difference(&left).cloned().collect::<Vec<_>>()
            );
        }
        let rust_bug = present(&rust_cases, name, "bugs");
        let exhaustive_bug = present(&exhaustive_cases, name, "bugs");
        let rust_deadlock = present(&rust_cases, name, "deadlocks");
        let exhaustive_deadlock = present(&exhaustive_cases, name, "deadlocks");
        if rust_bug != exhaustive_bug || rust_deadlock != exhaustive_deadlock {
            failed = true;
            println!("MISS {name} bug_or_deadlock_presence");
        }
    }

    let spinlock_ok = |lines: &BTreeMap<String, Vec<String>>| {
        lines.get("spinlock").is_some_and(|rows| {
            !rows.is_empty()
                && rows
                    .iter()
                    .all(|line| mem_values(line).get(1).is_some_and(|value| value == "2"))
        })
    };
    check_named(
        "spinlock_finished_counter",
        "spinlock_finished_counter",
        spinlock_ok(&rust_lines) && spinlock_ok(&exhaustive_lines),
        &mut failed,
    );
    check_named(
        "mutex_deadlock_reached",
        "mutex_deadlock_reached",
        present(&rust_cases, "mutex_deadlock", "deadlocks")
            && present(&exhaustive_cases, "mutex_deadlock", "deadlocks"),
        &mut failed,
    );
    check_named(
        "unlock_requires_owner",
        "mutex_cycle_deadlock_reached",
        present(&rust_cases, "unlock_requires_owner", "deadlocks")
            && present(&exhaustive_cases, "unlock_requires_owner", "deadlocks"),
        &mut failed,
    );
    check_named(
        "racy_increment_bug",
        "trace_equiv_same_outcome",
        present(&rust_cases, "racy_increment", "bugs")
            && present(&exhaustive_cases, "racy_increment", "bugs"),
        &mut failed,
    );
    check_named(
        "store_buffering_tso_bug",
        "tso_trace_equiv_same_outcome",
        present(&rust_cases, "store_buffering_tso", "bugs")
            && present(&exhaustive_cases, "store_buffering_tso", "bugs"),
        &mut failed,
    );
    check_named(
        "store_buffering_sc_safe",
        "trace_equiv_preserves_final_memory",
        !present(&rust_cases, "store_buffering_sc", "bugs")
            && !present(&exhaustive_cases, "store_buffering_sc", "bugs"),
        &mut failed,
    );

    Ok(if failed { 1 } else { 0 })
}
