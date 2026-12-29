#![allow(dead_code)]

#[path = "../zcheck/eval.rs"]
mod eval;
#[path = "../zgen/emit.rs"]
mod emit;

use std::fs;
use std::path::PathBuf;
use std::process;

fn main() {
    let zed = eval::default_zed_path();
    let text = fs::read_to_string(&zed).unwrap_or_else(|err| {
        eprintln!("{}: {err}", zed.display());
        process::exit(2);
    });
    let funs = eval::parse_spec(&text).unwrap_or_else(|err| {
        eprintln!("{err}");
        process::exit(2);
    });
    let out = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/generated/opdr.rs");
    if let Some(parent) = out.parent() {
        fs::create_dir_all(parent).unwrap_or_else(|err| {
            eprintln!("{}: {err}", parent.display());
            process::exit(2);
        });
    }
    fs::write(&out, emit::emit(&funs)).unwrap_or_else(|err| {
        eprintln!("{}: {err}", out.display());
        process::exit(2);
    });
    println!("wrote {} ({} functions)", out.display(), funs.len());
}
