mod compare;
mod cover;
mod driver;
mod eval;

use std::path::PathBuf;
use std::process;

pub fn main() {
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("--compare") => {
            let left = args.next().unwrap_or_else(|| {
                eprintln!("usage: zcheck --compare Z_OUTCOMES OCAML_OUTCOMES");
                process::exit(2);
            });
            let right = args.next().unwrap_or_else(|| {
                eprintln!("usage: zcheck --compare Z_OUTCOMES OCAML_OUTCOMES");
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
        Some("--cover") => {
            let rust = args.next().unwrap_or_else(|| {
                eprintln!("usage: zcheck --cover RUST_OUTCOMES EXHAUSTIVE_OUTCOMES");
                process::exit(2);
            });
            let exhaustive = args.next().unwrap_or_else(|| {
                eprintln!("usage: zcheck --cover RUST_OUTCOMES EXHAUSTIVE_OUTCOMES");
                process::exit(2);
            });
            match cover::cover(&PathBuf::from(rust), &PathBuf::from(exhaustive)) {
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
            if let Err(err) = driver::run() {
                eprintln!("{err}");
                process::exit(2);
            }
        }
    }
}
