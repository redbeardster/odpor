use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

fn cases(path: &Path) -> Result<BTreeMap<String, String>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut found = BTreeMap::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("CASE ") {
            let name = rest.split_whitespace().next().unwrap_or("").to_string();
            found.insert(name, line.to_string());
        }
    }
    Ok(found)
}

fn observations(path: &Path) -> Result<BTreeMap<String, BTreeSet<String>>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut found: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("OBS ") {
            let mut parts = rest.splitn(2, ' ');
            let name = parts.next().unwrap_or("").to_string();
            let obs = parts.next().unwrap_or("").split_whitespace().collect::<String>();
            found.entry(name).or_default().insert(obs);
        }
    }
    Ok(found)
}

pub fn compare(left: &Path, right: &Path) -> Result<i32, String> {
    let left_cases = cases(left)?;
    let right_cases = cases(right)?;
    let left_obs = observations(left)?;
    let right_obs = observations(right)?;
    let mut failed = false;
    let mut names: BTreeSet<String> = left_cases.keys().cloned().collect();
    names.extend(right_cases.keys().cloned());
    for name in names {
        let same_case = left_cases.get(&name) == right_cases.get(&name);
        let same_obs = left_obs.get(&name) == right_obs.get(&name);
        if same_case && same_obs {
            println!(
                "SAME {name} observations={}",
                left_obs.get(&name).map(BTreeSet::len).unwrap_or(0)
            );
        } else {
            failed = true;
            println!("DIFF {name}");
            if !same_case {
                println!("  generated {}", left_cases.get(&name).map(String::as_str).unwrap_or("<missing>"));
                println!("  checker   {}", right_cases.get(&name).map(String::as_str).unwrap_or("<missing>"));
            }
            if !same_obs {
                println!("  generated obs {:?}", left_obs.get(&name));
                println!("  checker   obs {:?}", right_obs.get(&name));
            }
        }
    }
    Ok(if failed { 1 } else { 0 })
}
