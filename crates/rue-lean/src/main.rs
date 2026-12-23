//! `rue-lean`: inspect Lean `.olean` files.
//!
//! ```text
//! rue-lean decls <file.olean> [prefix]   declarations, with their types
//! rue-lean stats <file.olean>            counts by kind
//! ```
//!
//! `X.olean` is read together with `X.olean.private` when that exists, so
//! theorems come with their proofs.

use rue_lean::{decl::show, open_module, Reader};
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (Some(cmd), Some(path)) = (args.first(), args.get(1)) else {
        eprintln!("usage: rue-lean decls <file.olean> [prefix] | rue-lean stats <file.olean>");
        return ExitCode::from(2);
    };
    let olean = match open_module(path) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("{path}: {e}");
            return ExitCode::FAILURE;
        }
    };
    let mut r = Reader::new(&olean);
    let decls = match r.decls() {
        Ok(d) => d,
        Err(e) => {
            eprintln!("{path}: {e}");
            return ExitCode::FAILURE;
        }
    };
    match cmd.as_str() {
        "decls" => {
            let prefix = args.get(2).map(String::as_str).unwrap_or("");
            for d in &decls {
                let n = d.name.to_string();
                if !n.starts_with(prefix) {
                    continue;
                }
                let mut s = String::new();
                show(&d.ty, &mut Vec::new(), &mut s);
                println!("{} {n} : {s}", d.kind_word());
            }
        }
        "stats" => {
            println!("Lean {}", olean.header.lean_version);
            let mut counts: Vec<(&str, usize)> = Vec::new();
            for d in &decls {
                match counts.iter_mut().find(|c| c.0 == d.kind_word()) {
                    Some(c) => c.1 += 1,
                    None => counts.push((d.kind_word(), 1)),
                }
            }
            for (k, n) in counts {
                println!("{k} {n}");
            }
        }
        _ => {
            eprintln!("unknown command `{cmd}`");
            return ExitCode::from(2);
        }
    }
    ExitCode::SUCCESS
}
