//! `lee dump --ir`: the erased program as text, for the Lee backend.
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
use lee_core::Name;
use std::collections::{HashMap, HashSet};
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

pub(crate) fn write_ir(ir: &Ir, out: &mut String, globals: &mut Vec<Name>) {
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

/// The program reachable from `roots`, optimized (`crate::opt`) unless
/// `LEE_NO_OPT` is set.
/// Everything reachable from `roots` as IR, optimized (unless
/// `LEE_NO_OPT`), and the primitives among them. `world` turns on the
/// world-passing rewrite of `IO` (the native backend's form).
pub fn optimized(
    src: &Source,
    roots: &[Name],
    world: bool,
    tag: &str,
) -> RResult<(HashMap<Name, Ir>, HashMap<Name, String>)> {
    // Everything reachable, as IR.
    let mut defs: HashMap<Name, Ir> = HashMap::new();
    let mut prims: HashMap<Name, String> = HashMap::new();
    let mut order: Vec<Name> = Vec::new();
    let mut seen: HashSet<Name> = roots.iter().cloned().collect();
    let mut queue: std::collections::VecDeque<Name> = roots.iter().cloned().collect();
    while let Some(n) = queue.pop_front() {
        order.push(n.clone());
        if let Some(p) = prim_name(src, &n) {
            prims.insert(n, p);
            continue;
        }
        let ir = global_ir(src, &n)?;
        let mut globals = Vec::new();
        write_ir(&ir, &mut String::new(), &mut globals);
        defs.insert(n, ir);
        for g in globals {
            if seen.insert(g.clone()) {
                queue.push_back(g);
            }
        }
    }
    if std::env::var_os("LEE_NO_OPT").is_none() {
        let mut opt = crate::opt::Opt::new(defs, prims.keys().cloned().collect());
        opt.tag = tag.to_string();
        opt.prim_arity = prims
            .iter()
            .filter_map(|(n, p)| Some((n.clone(), Prim::lookup(p)?.1 as usize)))
            .collect();
        for n in &order {
            if let Some(ir) = opt.defs.get(n).cloned() {
                let ir = opt.simp(&ir, 0);
                opt.defs.insert(n.clone(), ir);
            }
        }
        order.extend(opt.added.iter().cloned());
        if world && std::env::var_os("LEE_NO_WORLD").is_none() {
            opt.raise_io();
        }
        if std::env::var_os("LEE_NO_CSE").is_none() {
            let names: Vec<Name> = opt.defs.keys().cloned().collect();
            for n in names {
                let ir = opt.defs[&n].clone();
                let ir = opt.cse(&ir);
                opt.defs.insert(n, ir);
            }
        }
        if std::env::var_os("LEE_NO_DROP_ERASED").is_none() {
            opt.drop_erased_params();
        }
        if std::env::var_os("LEE_NO_CLOSED").is_none() {
            let mut names: Vec<Name> = opt.defs.keys().cloned().collect();
            names.sort();
            for n in names {
                let ir = opt.defs[&n].clone();
                let ir = opt.extract_closed(&n, &ir);
                opt.defs.insert(n, ir);
            }
        }
        defs = opt.defs;
    }
    Ok((defs, prims))
}

pub fn export(src: &Source, roots: &[Name]) -> RResult<String> {
    let (defs, prims) = optimized(src, roots, true, "")?;
    // Emit what is still reachable, in order of first reach.
    let mut out = String::new();
    let mut seen: HashSet<Name> = roots.iter().cloned().collect();
    let mut queue: std::collections::VecDeque<Name> = roots.iter().cloned().collect();
    while let Some(n) = queue.pop_front() {
        if let Some(p) = prims.get(&n) {
            let (_, arity) = Prim::lookup(p).unwrap();
            out.push_str("(prim ");
            quote(&n, &mut out);
            out.push(' ');
            quote(p, &mut out);
            let _ = writeln!(out, " {arity})");
            continue;
        }
        let Some(ir) = defs.get(&n) else {
            return Err(format!("unknown global `{n}`"));
        };
        let mut globals = Vec::new();
        out.push_str("(def ");
        quote(&n, &mut out);
        out.push(' ');
        write_ir(ir, &mut out, &mut globals);
        out.push_str(")\n");
        for g in globals {
            if seen.insert(g.clone()) {
                queue.push_back(g);
            }
        }
    }
    Ok(out)
}
