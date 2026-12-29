#[path = "../zgen/runtime.rs"]
mod runtime;
#[path = "../generated/opdr.rs"]
mod generated;
#[path = "../zgen/driver.rs"]
mod driver;
#[path = "../zgen/compare.rs"]
mod compare;

use std::path::PathBuf;
use std::process;

fn main() {
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("--compare") => {
            let left = args.next().unwrap_or_else(|| {
                eprintln!("usage: zrun --compare GENERATED_OUTCOMES CHECKER_OUTCOMES");
                process::exit(2);
            });
            let right = args.next().unwrap_or_else(|| {
                eprintln!("usage: zrun --compare GENERATED_OUTCOMES CHECKER_OUTCOMES");
                process::exit(2);
            });
            match compare::compare(&PathBuf::from(left), &PathBuf::from(right)) {
                Ok(code) => process::exit(code),
                Err(err) => {
                    eprintln!("{err}");
                    process::exit(2);
                }
            }
        }
        Some(other) => {
            eprintln!("unknown argument {other}");
            process::exit(2);
        }
        None => {
            let mut rt = runtime::Rt::new(generated::generated_funs(), generated::generated_arities());
            if let Err(err) = driver::run(&mut rt) {
                eprintln!("{err}");
                process::exit(2);
            }
        }
    }
}
