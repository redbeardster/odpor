use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use super::eval::ZError;

type Result<T> = std::result::Result<T, ZError>;

pub(crate) fn observations(path: &Path) -> Result<BTreeMap<String, BTreeSet<Vec<String>>>> {
    let text = fs::read_to_string(path).map_err(|e| ZError(format!("{}: {e}", path.display())))?;
    let mut found: BTreeMap<String, BTreeSet<Vec<String>>> = BTreeMap::new();
    for line in text.lines() {
        if !line.starts_with("OBS ") {
            continue;
        }
        let rest = &line["OBS ".len()..];
        let name = rest.split_whitespace().next().unwrap_or("").to_string();
        let nums = numbers(rest);
        found.entry(name).or_default().insert(nums);
    }
    Ok(found)
}

pub(crate) fn cases(path: &Path) -> Result<BTreeMap<String, BTreeMap<String, String>>> {
    let text = fs::read_to_string(path).map_err(|e| ZError(format!("{}: {e}", path.display())))?;
    let mut found = BTreeMap::new();
    for line in text.lines() {
        if !line.starts_with("CASE ") {
            continue;
        }
        let mut parts = line.split_whitespace();
        parts.next();
        let name = parts.next().unwrap_or("").to_string();
        let mut fields = BTreeMap::new();
        for item in parts {
            if let Some((key, value)) = item.split_once('=') {
                fields.insert(key.to_string(), value.to_string());
            }
        }
        found.insert(name, fields);
    }
    Ok(found)
}

fn numbers(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '-' || chars[i].is_ascii_digit() {
            let start = i;
            if chars[i] == '-' {
                i += 1;
                if i >= chars.len() || !chars[i].is_ascii_digit() {
                    i = start + 1;
                    continue;
                }
            }
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
            }
            out.push(chars[start..i].iter().collect());
        } else {
            i += 1;
        }
    }
    out
}

fn field<'a>(
    cases: &'a BTreeMap<String, BTreeMap<String, String>>,
    name: &str,
    key: &str,
) -> &'a str {
    cases
        .get(name)
        .and_then(|fields| fields.get(key))
        .map(String::as_str)
        .unwrap_or("0")
}

pub fn compare(left_path: &Path, right_path: &Path) -> Result<i32> {
    let left_obs = observations(left_path)?;
    let right_obs = observations(right_path)?;
    let left_cases = cases(left_path)?;
    let right_cases = cases(right_path)?;
    let mut names: BTreeSet<String> = BTreeSet::new();
    names.extend(left_obs.keys().cloned());
    names.extend(right_obs.keys().cloned());
    names.extend(left_cases.keys().cloned());
    names.extend(right_cases.keys().cloned());
    let mut failed = false;
    for name in names {
        let left = left_obs.get(&name).cloned().unwrap_or_default();
        let right = right_obs.get(&name).cloned().unwrap_or_default();
        if left != right {
            failed = true;
            println!("DIFF {name}");
            let only_left: Vec<_> = left.difference(&right).cloned().collect();
            let only_right: Vec<_> = right.difference(&left).cloned().collect();
            println!("  only z: {only_left:?}");
            println!("  only ocaml: {only_right:?}");
        } else {
            println!(
                "SAME {name} observations={} z_bugs={} ocaml_bugs={} z_deadlocks={} ocaml_deadlocks={}",
                left.len(),
                field(&left_cases, &name, "bugs"),
                field(&right_cases, &name, "bugs"),
                field(&left_cases, &name, "deadlocks"),
                field(&right_cases, &name, "deadlocks"),
            );
        }
        let zb = field(&left_cases, &name, "bugs") != "0";
        let ob = field(&right_cases, &name, "bugs") != "0";
        let zd = field(&left_cases, &name, "deadlocks") != "0";
        let od = field(&right_cases, &name, "deadlocks") != "0";
        if zb != ob || zd != od {
            failed = true;
            println!("DIFF {name} bug_or_deadlock_presence");
        }
    }
    Ok(if failed { 1 } else { 0 })
}
