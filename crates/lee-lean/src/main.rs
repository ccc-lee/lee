//! `lee-lean`: inspect Lean `.olean` files.
//!
//! ```text
//! lee-lean decls <file.olean> [prefix]   declarations, with their types
//! lee-lean stats <file.olean>            counts by kind
//! lee-lean value <file.olean> <name>     the value of a definition or theorem
//! lee-lean import <Module> [--all] <name>... [-o out.core]
//!     translates the named declarations and all they need into Lee's
//!     kernel, which checks each; prints what became of each one and
//!     writes the checked ones as `.core`
//! ```
//!
//! `X.olean` is read together with `X.olean.private` when that exists, so
//! theorems come with their proofs.

use lee_lean::{decl::show, open_module, Reader};
use std::process::ExitCode;

fn import(args: &[String]) -> ExitCode {
    use lee_lean::to_core::{Importer, Outcome};
    let Some(lib) = lee_lean::lean_libdir() else {
        eprintln!("lee-lean: no Lean toolchain (set LEAN_LIB)");
        return ExitCode::from(2);
    };
    let mut out: Option<String> = None;
    let mut names = Vec::new();
    let mut all = false;
    let mut it = args.iter();
    let Some(module) = it.next() else {
        eprintln!("usage: lee-lean import <Module> <name>... [-o out.core]");
        return ExitCode::from(2);
    };
    while let Some(a) = it.next() {
        if a == "-o" {
            out = it.next().cloned();
        } else if a == "--all" {
            all = true;
        } else {
            names.push(a.clone());
        }
    }
    let mut im = Importer::new(lib);
    if let Err(e) = im.load(module) {
        eprintln!("lee-lean: {module}: {e}");
        return ExitCode::FAILURE;
    }
    if all {
        names.extend(im.names());
    }
    let base = im.env.groups().len();
    let mut ok = true;
    for n in &names {
        if matches!(im.import(n), Outcome::Refused(_)) {
            ok = false;
        }
    }
    let (mut added, mut matched, mut renamed, mut refused) = (0, 0, 0, 0);
    for (n, o) in &im.outcomes {
        match o {
            Outcome::Added => added += 1,
            Outcome::Matched => matched += 1,
            Outcome::Renamed(new) => {
                renamed += 1;
                println!("renamed {n}: Lee's is defined differently; Lean's is `{new}`");
            }
            Outcome::Refused(why) => {
                refused += 1;
                println!("refused {n}: {why}");
            }
        }
    }
    println!("added {added}, matched {matched}, renamed {renamed}, refused {refused}");
    if let Some(path) = out {
        let mut text =
            String::from("-- Imported from Lean by lee-lean; recheck with lee-check.\n\n");
        for g in &im.env.groups()[base..] {
            text.push_str(&lee_core::print::group_to_string(&im.env, g));
            text.push('\n');
        }
        if let Err(e) = std::fs::write(&path, text) {
            eprintln!("lee-lean: {path}: {e}");
            return ExitCode::from(2);
        }
    }
    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn main() -> ExitCode {
    // Deep terms (long chains in large modules) recurse deeply in the
    // kernel and the decoder: run on a thread with a large stack (address
    // space only; untouched pages cost no memory).
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(real_main)
        .expect("spawn")
        .join()
        .unwrap_or(ExitCode::FAILURE)
}

fn real_main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("import") {
        return import(&args[1..]);
    }
    let (Some(cmd), Some(path)) = (args.first(), args.get(1)) else {
        eprintln!("usage: lee-lean decls <file.olean> [prefix] | lee-lean stats <file.olean>");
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
        "value" => {
            let want = args.get(2).map(String::as_str).unwrap_or("");
            for d in decls.iter().filter(|d| d.name.to_string() == want) {
                let v = match &d.kind {
                    lee_lean::Kind::Def { value, .. }
                    | lee_lean::Kind::Thm { value }
                    | lee_lean::Kind::Opaque { value, .. } => value,
                    _ => continue,
                };
                let mut s = String::new();
                show(v, &mut Vec::new(), &mut s);
                println!("{s}");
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
