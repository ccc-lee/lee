//! `rue-check`: rechecks `.core` files with the kernel alone.
//!
//! It links no elaborator. Exit status: 0 passed, 1 refused, 2 wrong call or
//! unreadable file, 3 a limit was met.

use rue_core::env::DeclKind;
use rue_core::print::{decl_to_string, group_to_string, statement_to_string};
use rue_core::syntax::parse_file;
use rue_core::{add_command, group_hash, prelude, ErrorKind, Name};
use std::process::ExitCode;

const USAGE: &str = "\
usage: rue-check [options] FILE.core...

Checks each file in order, in one environment that starts with the prelude.

options:
  --show NAME          print what NAME states and rests on, and its axioms
  --allow-axioms A,B   accept these axioms (any other axiom but Quot.sound is refused)
  --any-axiom          accept every axiom
  --hashes             print the content hash of each declaration group
  -q                   print nothing on success";

struct Opts {
    files: Vec<String>,
    show: Vec<String>,
    allow: Vec<String>,
    any_axiom: bool,
    hashes: bool,
    quiet: bool,
}

fn parse_args() -> Result<Opts, String> {
    let mut o = Opts {
        files: vec![],
        show: vec![],
        allow: vec![],
        any_axiom: false,
        hashes: false,
        quiet: false,
    };
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "-h" | "--help" => return Err(String::new()),
            "--show" => o.show.push(args.next().ok_or("--show needs a name")?),
            "--allow-axioms" => o.allow.extend(
                args.next()
                    .ok_or("--allow-axioms needs names")?
                    .split(',')
                    .map(String::from),
            ),
            "--any-axiom" => o.any_axiom = true,
            "--hashes" => o.hashes = true,
            "-q" => o.quiet = true,
            s if s.starts_with('-') => return Err(format!("unknown option `{s}`")),
            _ => o.files.push(a),
        }
    }
    if o.files.is_empty() {
        return Err("no input files".into());
    }
    Ok(o)
}

fn main() -> ExitCode {
    let o = match parse_args() {
        Ok(o) => o,
        Err(e) => {
            if !e.is_empty() {
                eprintln!("rue-check: {e}");
            }
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    let mut env = prelude::environment();
    let base = env.groups().len();
    let mut count = 0usize;
    for f in &o.files {
        let src = match std::fs::read_to_string(f) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("rue-check: {f}: {e}");
                return ExitCode::from(2);
            }
        };
        let cmds = match parse_file(&src) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("{f}:{e}");
                return ExitCode::from(1);
            }
        };
        for c in &cmds {
            match add_command(&mut env, c) {
                Ok(names) => count += names.len(),
                Err(e) => {
                    eprintln!("{f}: `{}` refused: {e}", c.name());
                    return ExitCode::from(if e.kind == ErrorKind::Limit { 3 } else { 1 });
                }
            }
        }
    }
    // Axioms: refused unless allowed. `Quot.sound` is standard: the
    // quotient constants are part of the kernel's theory.
    let mut bad = Vec::new();
    for n in env.order().to_vec() {
        let d = env.get(&n).unwrap();
        if matches!(d.kind, DeclKind::Axiom)
            && !o.any_axiom
            && &*n != "Quot.sound"
            && !o.allow.iter().any(|a| **a == *n)
        {
            bad.push(n.clone());
        }
    }
    if !bad.is_empty() {
        let names: Vec<String> = bad.iter().map(|n| n.to_string()).collect();
        eprintln!(
            "rue-check: axioms not allowed: {} (use --allow-axioms)",
            names.join(", ")
        );
        return ExitCode::from(1);
    }
    for name in &o.show {
        if env.get(name).is_none() {
            eprintln!("rue-check: --show {name}: not declared");
            return ExitCode::from(1);
        }
        println!("-- statement of {name}, after all that it rests on");
        let mut printed_groups: Vec<usize> = Vec::new();
        for dep in env.statement_closure(name) {
            let d = env.get(&dep).unwrap();
            if d.builtin {
                continue;
            }
            // Print the whole group of an inductive once, other declarations in full,
            // but a theorem only by its statement (its proof does not change what it says).
            let gi = env.groups().iter().position(|g| g.contains(&dep)).unwrap();
            if printed_groups.contains(&gi) {
                continue;
            }
            printed_groups.push(gi);
            let g: Vec<Name> = env.groups()[gi].clone();
            let text = match &d.kind {
                DeclKind::Theorem { .. } => format!("{}\n", statement_to_string(d)),
                DeclKind::Inductive { .. } | DeclKind::Ctor { .. } | DeclKind::Rec { .. } => {
                    group_to_string(&env, &g)
                }
                _ => decl_to_string(d),
            };
            if o.hashes {
                println!("-- content hash of {}: {}", g[0], group_hash(&env, &g));
            } else {
                print!("{text}");
            }
        }
        let axioms = env.axioms_of(name);
        if axioms.is_empty() {
            println!("-- axioms: none");
        } else {
            let names: Vec<String> = axioms.iter().map(|n| n.to_string()).collect();
            println!("-- axioms: {}", names.join(", "));
        }
    }
    if o.hashes && o.show.is_empty() {
        for g in &env.groups()[base..] {
            println!("{} {}", group_hash(&env, g), g[0]);
        }
    }
    if !o.quiet {
        println!("passed: {count} declarations");
    }
    ExitCode::SUCCESS
}
