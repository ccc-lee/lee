//! `ruec dump --ir`: the erased program as text, for the Rue backend.
//!
//! ```text
//! file  ::= item*
//! item  ::= (def "name" ir) | (prim "name" "primitive" arity)
//! ir    ::= x12 | (global "name") | (nat 123) | (str "…") | erased
//!         | (fun (x1 x2) ir) | (app ir ir+) | (let x3 ir ir)
//!         | (ctor tag ir*) | (case ir ((x1 x2) ir)*) | (panic "…")
//! ```
//!
//! Strings are written with `\"`, `\\`, `\n` and `\u{…}` escapes for other
//! control characters. Items come in the order they are first reached
//! from the roots.

use crate::bytecode::Prim;
use crate::erase::Ir;
use crate::{global_ir, prim_name, RResult, Source};
use rue_core::Name;
use std::collections::HashSet;
use std::fmt::Write;

fn quote(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{{{:x}}}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn write_ir(ir: &Ir, out: &mut String, globals: &mut Vec<Name>) {
    match ir {
        Ir::Var(v) => {
            let _ = write!(out, "x{v}");
        }
        Ir::Global(n) => {
            out.push_str("(global ");
            quote(n, out);
            out.push(')');
            globals.push(n.clone());
        }
        Ir::Lit(n) => {
            let _ = write!(out, "(nat {n})");
        }
        Ir::Str(s) => {
            out.push_str("(str ");
            quote(s, out);
            out.push(')');
        }
        Ir::Erased => out.push_str("erased"),
        Ir::Lam(ps, b) => {
            out.push_str("(fun (");
            for (i, p) in ps.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                let _ = write!(out, "x{p}");
            }
            out.push_str(") ");
            write_ir(b, out, globals);
            out.push(')');
        }
        Ir::App(f, args) => {
            out.push_str("(app ");
            write_ir(f, out, globals);
            for a in args {
                out.push(' ');
                write_ir(a, out, globals);
            }
            out.push(')');
        }
        Ir::Let(v, x, b) => {
            let _ = write!(out, "(let x{v} ");
            write_ir(x, out, globals);
            out.push(' ');
            write_ir(b, out, globals);
            out.push(')');
        }
        Ir::Ctor(tag, fs) => {
            let _ = write!(out, "(ctor {tag}");
            for f in fs {
                out.push(' ');
                write_ir(f, out, globals);
            }
            out.push(')');
        }
        Ir::Case(s, arms) => {
            out.push_str("(case ");
            write_ir(s, out, globals);
            for (fs, b) in arms {
                out.push_str(" ((");
                for (i, f) in fs.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    let _ = write!(out, "x{f}");
                }
                out.push_str(") ");
                write_ir(b, out, globals);
                out.push(')');
            }
            out.push(')');
        }
        Ir::Panic(msg) => {
            out.push_str("(panic ");
            quote(msg, out);
            out.push(')');
        }
    }
}

/// The program reachable from `roots`.
pub fn export(src: &Source, roots: &[Name]) -> RResult<String> {
    let mut out = String::new();
    let mut seen: HashSet<Name> = HashSet::new();
    let mut queue: std::collections::VecDeque<Name> = roots.iter().cloned().collect();
    for r in roots {
        seen.insert(r.clone());
    }
    while let Some(n) = queue.pop_front() {
        if let Some(p) = prim_name(src, &n) {
            let (_, arity) = Prim::lookup(&p).unwrap();
            out.push_str("(prim ");
            quote(&n, &mut out);
            out.push(' ');
            quote(&p, &mut out);
            let _ = writeln!(out, " {arity})");
            continue;
        }
        let ir = global_ir(src, &n)?;
        let mut globals = Vec::new();
        out.push_str("(def ");
        quote(&n, &mut out);
        out.push(' ');
        write_ir(&ir, &mut out, &mut globals);
        out.push_str(")\n");
        for g in globals {
            if seen.insert(g.clone()) {
                queue.push_back(g);
            }
        }
    }
    Ok(out)
}
