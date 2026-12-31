//! Erasure and the bytecode virtual machine.
//!
//! [`Program`] compiles, on demand, every global a computation reaches:
//! core terms are erased to an untyped IR ([`erase`]), compiled to bytecode
//! ([`bytecode`]) and run by a stack machine ([`vm`]).

pub mod bytecode;
pub mod erase;
pub mod export;
pub mod ffi;
pub mod opt;
mod tls;
pub mod value;
pub mod vm;

use bytecode::{compile_fn, Code, Linker, Op, Prim};
use erase::{Eraser, Ir};
use lee_core::env::{DeclKind, Environment};
use lee_core::expr::Kind;
use lee_core::{Expr, Name, TypeChecker};
use std::collections::HashMap;
use std::rc::Rc;
use value::{Closure, Value};
use vm::{Global, Machine};

/// What the elaborator hands over: runtime values (where they differ from
/// the kernel's) and primitives that replace definitions.
pub struct Source<'a> {
    pub env: &'a Environment,
    pub defs: &'a HashMap<Name, (Vec<Name>, Expr)>,
    pub externs: &'a HashMap<Name, String>,
    pub inline: &'a std::collections::HashSet<Name>,
}

pub struct Program<'a> {
    src: Source<'a>,
    pub m: Machine,
    index: HashMap<Name, u32>,
    todo: Vec<(Name, u32)>,
    /// Optimized IR (`optimize`), used in place of a global's own.
    opt: HashMap<Name, Ir>,
    /// Optimizer runs so far (each tags the names it adds).
    runs: u32,
}

impl Linker for Program<'_> {
    fn global(&mut self, n: &Name) -> u32 {
        if let Some(g) = self.index.get(n) {
            return *g;
        }
        let g = self.m.globals.len() as u32;
        self.m.globals.push(Global::Ready(Value::Erased));
        self.m.global_names.push(n.to_string());
        self.index.insert(n.clone(), g);
        self.todo.push((n.clone(), g));
        g
    }

    fn constant(&mut self, v: Value) -> u32 {
        self.m.consts.push(v);
        (self.m.consts.len() - 1) as u32
    }

    fn add_code(&mut self, c: Code) -> u32 {
        self.m.codes.push(c);
        (self.m.codes.len() - 1) as u32
    }
}

pub type RResult<T> = Result<T, String>;

impl<'a> Program<'a> {
    pub fn new(src: Source<'a>, out: Box<dyn std::io::Write>) -> Self {
        Program {
            src,
            m: Machine::new(out),
            index: HashMap::new(),
            todo: Vec::new(),
            opt: HashMap::new(),
            runs: 0,
        }
    }

    fn prim_of(&self, n: &Name) -> Option<(Prim, u32)> {
        if let Some(p) = self.src.externs.get(n) {
            return Prim::lookup(p);
        }
        match self.src.env.get(n) {
            Some(d) if d.builtin => Prim::lookup(n),
            _ => None,
        }
    }

    fn set(&mut self, g: u32, ir: Ir, name: &str) -> RResult<()> {
        if std::env::var("LEE_VMDEBUG").is_ok() {
            eprintln!("ir {name}: {ir:?}");
        }
        let slot = match ir {
            Ir::Lam(ps, body) => {
                let code = compile_fn(self, name, &ps, &[], &body)?;
                Global::Ready(Value::Closure(Rc::new(Closure { code, env: vec![] })))
            }
            Ir::Erased => Global::Ready(Value::Erased),
            other => Global::Caf(compile_fn(self, name, &[], &[], &other)?),
        };
        self.m.globals[g as usize] = slot;
        Ok(())
    }

    fn build(&mut self, n: &Name, g: u32) -> RResult<()> {
        if std::env::var("LEE_VMDEBUG").is_ok() {
            eprintln!("build {n}");
        }
        if let Some((p, arity)) = self.prim_of(n) {
            let code = self.add_code(Code {
                name: n.to_string(),
                arity,
                nslots: arity,
                ops: vec![Op::Prim(p)],
                tables: vec![],
            });
            self.m.globals[g as usize] =
                Global::Ready(Value::Closure(Rc::new(Closure { code, env: vec![] })));
            return Ok(());
        }
        let ir = match self.opt.get(n) {
            Some(ir) => ir.clone(),
            None => global_ir(&self.src, n)?,
        };
        self.set(g, ir, n)
    }

    fn link(&mut self) -> RResult<()> {
        while let Some((n, g)) = self.todo.pop() {
            self.build(&n, g)?;
        }
        Ok(())
    }

    /// Optimizes everything reachable from `roots` as the native backend
    /// does (inlining, specialization; not its world-passing `IO`): globals
    /// built from now on use it. Off with `LEE_NO_OPT`.
    pub fn optimize(&mut self, roots: &[Name]) -> RResult<()> {
        if std::env::var_os("LEE_NO_OPT").is_some() {
            return Ok(());
        }
        self.runs += 1;
        let tag = format!("v{}_", self.runs);
        let (defs, _) = export::optimized(&self.src, roots, false, &tag)?;
        for (n, d) in defs {
            if !self.index.contains_key(&n) {
                self.opt.insert(n, d);
            }
        }
        Ok(())
    }

    /// Evaluates a closed term.
    pub fn eval(&mut self, e: &Expr) -> RResult<Value> {
        let env = self.src.env;
        let mut er = Eraser::new(env, vec![], self.src.inline);
        let ir = er.erase_arg(e)?;
        if std::env::var("LEE_VMDEBUG").is_ok() {
            eprintln!("eval ir: {ir:?}");
        }
        // The globals it reaches that are neither built nor optimized yet
        // are optimized first (as `optimize`).
        if std::env::var_os("LEE_NO_OPT").is_none() {
            let mut gs = Vec::new();
            export::write_ir(&ir, &mut String::new(), &mut gs);
            gs.retain(|g| !self.index.contains_key(g) && !self.opt.contains_key(g));
            if !gs.is_empty() {
                self.runs += 1;
                let tag = format!("v{}_", self.runs);
                let (defs, _) = export::optimized(&self.src, &gs, false, &tag)?;
                for (n, d) in defs {
                    if !self.index.contains_key(&n) {
                        self.opt.entry(n).or_insert(d);
                    }
                }
            }
        }
        let code = compile_fn(self, "#eval", &[], &[], &ir)?;
        self.link()?;
        if std::env::var("LEE_VMDEBUG").is_ok() {
            for (i, c) in self.m.codes.iter().enumerate() {
                eprintln!(
                    "code {i} {} arity {} slots {}: {:?} {:?}",
                    c.name, c.arity, c.nslots, c.ops, c.tables
                );
            }
        }
        self.m.run_code(code)
    }

    /// Runs an `IO` action: applies it to the world.
    pub fn run_io(&mut self, action: Value) -> RResult<Value> {
        self.m.call(action, vec![Value::Tag(0)])
    }

    pub fn flush(&mut self) {
        let _ = self.m.out.flush();
    }

    /// Shows a value of type `ty`, as `#eval` prints it.
    pub fn show(&self, v: &Value, ty: &Expr) -> String {
        let mut tc = TypeChecker::new(self.src.env, vec![], vec![]);
        show(&mut tc, self.src.env, v, ty)
    }
}

impl<'a> Eraser<'a> {
    pub fn with_unfold(
        env: &'a Environment,
        lparams: Vec<Name>,
        unfold: Vec<Name>,
        inline: &'a std::collections::HashSet<Name>,
    ) -> Self {
        let mut e = Eraser::new(env, lparams, inline);
        e.set_unfold(unfold);
        e
    }
}

fn show(tc: &mut TypeChecker, env: &Environment, v: &Value, ty: &Expr) -> String {
    let ty = tc.whnf(ty).unwrap_or_else(|_| ty.clone());
    let (h, args) = ty.unfold_apps();
    let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
    match (name.as_str(), v) {
        ("Nat", _) => v
            .to_big()
            .map(|n| n.to_string())
            .unwrap_or_else(|| "?".into()),
        ("Bool", Value::Tag(t)) => (if *t == 1 { "true" } else { "false" }).into(),
        ("String", _) => format!("{:?}", v.to_string_value().unwrap_or_default()),
        ("Char", _) => match v.to_char() {
            Some(c) => format!("{c:?}"),
            None => "?".into(),
        },
        ("PUnit", _) => "()".into(),
        // Unboxed: the value is the number.
        ("UInt8" | "UInt16" | "UInt32" | "UInt64", _) => v
            .to_big()
            .map(|n| n.to_string())
            .unwrap_or_else(|| "?".into()),
        // `Std.Int`: `ofNat n` is n, `negSucc n` is -(n + 1).
        ("Int", _) => match v.view() {
            Some((t, f)) => match f.first().and_then(|n| n.to_big()) {
                Some(n) if t == 0 => n.to_string(),
                Some(n) => format!("-{}", n.add(&lee_core::bignum::BigNat::from_u64(1))),
                None => "?".into(),
            },
            None => "?".into(),
        },
        ("List", _) if args.len() == 1 => {
            let mut items = Vec::new();
            let mut cur = v.clone();
            while let Some((1, f)) = cur.view() {
                items.push(show(tc, env, &f[0], &args[0]));
                cur = f[1].clone();
            }
            format!("[{}]", items.join(", "))
        }
        ("Array", _) if args.len() == 1 => match v.clone().into_array() {
            Some(a) => {
                let items: Vec<String> = a.iter().map(|x| show(tc, env, x, &args[0])).collect();
                format!("#[{}]", items.join(", "))
            }
            None => "?".into(),
        },
        ("Prod", _) if args.len() == 2 => match v.view() {
            Some((_, f)) if f.len() == 2 => format!(
                "({}, {})",
                show(tc, env, &f[0], &args[0]),
                show(tc, env, &f[1], &args[1])
            ),
            _ => "?".into(),
        },
        _ => show_ctor(tc, env, v, &name, &args),
    }
}

/// A constructor application, with field types from the constructor's type
/// when they do not depend on earlier fields.
fn show_ctor(
    tc: &mut TypeChecker,
    env: &Environment,
    v: &Value,
    ind: &str,
    args: &[Expr],
) -> String {
    let Some(DeclKind::Inductive { ctors, nparams, .. }) = env.get(ind).map(|d| &d.kind) else {
        return match v {
            Value::Erased => "_".into(),
            Value::Closure(_) | Value::Pap(_) => "<fun>".into(),
            _ => "<value>".into(),
        };
    };
    // An unboxed value is its one field.
    let unboxed_field;
    let (tag, fields) = if crate::erase::unboxed(env, ind) {
        unboxed_field = v.clone();
        (0, vec![unboxed_field])
    } else {
        let Some(tf) = v.view() else {
            return "_".into();
        };
        tf
    };
    // Dropped fields (proofs, types) print as `_`.
    let fields: Vec<Value> = match ctors.get(tag as usize) {
        Some(c) => {
            let mut it = fields.into_iter();
            crate::erase::relevant_fields(env, c)
                .iter()
                .map(|keep| {
                    if *keep {
                        it.next().unwrap_or(Value::Erased)
                    } else {
                        Value::Erased
                    }
                })
                .collect()
        }
        None => fields,
    };
    let Some(cname) = ctors.get(tag as usize) else {
        return "?".into();
    };
    let short = cname.rsplit('.').next().unwrap_or(cname);
    // `none` and `some` are exported: they print short, as in Lean.
    let head = if ind == "Option" {
        short.to_string()
    } else {
        format!("{ind}.{short}")
    };
    if fields.is_empty() {
        return head;
    }
    let mut cty = env
        .get(cname)
        .map(|d| d.ty.clone())
        .unwrap_or_else(Expr::prop);
    for a in args.iter().take(*nparams) {
        if let Kind::Pi(_, _, b) = cty.kind() {
            cty = b.instantiate1(a);
        }
    }
    let mut parts = vec![head];
    for f in &fields {
        let Kind::Pi(_, d, b) = cty.kind() else { break };
        let s = if d.is_closed() {
            show(tc, env, f, d)
        } else {
            "_".into()
        };
        parts.push(
            if s.contains(' ') && !s.starts_with('[') && !s.starts_with('(') {
                format!("({s})")
            } else {
                s
            },
        );
        cty = b.instantiate1(&Expr::prop());
    }
    parts.join(" ")
}

/// The primitive behind `n`, by name, if any.
pub fn prim_name(src: &Source, n: &Name) -> Option<String> {
    if let Some(p) = src.externs.get(n) {
        return Prim::lookup(p).map(|_| p.clone());
    }
    match src.env.get(n) {
        Some(d) if d.builtin => Prim::lookup(n).map(|_| n.to_string()),
        _ => None,
    }
}

/// The erased definition of a global that is not a primitive.
pub fn global_ir(src: &Source, n: &Name) -> RResult<Ir> {
    let env = src.env;
    let Some(decl) = env.get(n) else {
        return Err(format!("unknown constant `{n}`"));
    };
    Ok(match &decl.kind {
        DeclKind::Def { value, unfold, .. } => {
            let (lps, v) = match src.defs.get(n) {
                Some((l, v)) => (l.clone(), v.clone()),
                None => (decl.lparams.clone(), value.clone()),
            };
            let mut er = Eraser::with_unfold(env, lps, unfold.clone(), src.inline);
            if er.irrelevant(&v)? {
                Ir::Erased
            } else {
                er.erase(&v).map_err(|e| format!("{n}: {e}"))?
            }
        }
        DeclKind::Rec { .. } => {
            let mut er = Eraser::new(env, decl.lparams.clone(), src.inline);
            er.erase_rec(n).map_err(|e| format!("{n}: {e}"))?
        }
        DeclKind::Axiom => Ir::Panic(format!("the axiom `{n}` has no implementation")),
        // A quotient is represented by its elements.
        DeclKind::Quot if &**n == "Quot.mk" => Ir::Lam(vec![0, 1, 2], Box::new(Ir::Var(2))),
        DeclKind::Quot if &**n == "Quot.lift" => Ir::Lam(
            vec![0, 1, 2, 3, 4, 5],
            Box::new(Ir::App(Box::new(Ir::Var(3)), vec![Ir::Var(5)])),
        ),
        _ => Ir::Erased,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use lee_core::bignum::BigNat;
    use std::collections::HashSet;

    fn eval(e: &Expr) -> String {
        let env = lee_core::prelude::environment();
        let (defs, ext, inl) = (HashMap::new(), HashMap::new(), HashSet::new());
        let src = Source {
            env: &env,
            defs: &defs,
            externs: &ext,
            inline: &inl,
        };
        let mut p = Program::new(src, Box::new(std::io::sink()));
        let v = p.eval(e).unwrap();
        let ty = TypeChecker::new(&env, vec![], vec![]).infer(e).unwrap();
        p.show(&v, &ty)
    }

    fn nat(n: u64) -> Expr {
        Expr::nat(BigNat::from_u64(n))
    }

    fn app(f: &str, args: Vec<Expr>) -> Expr {
        Expr::apps(Expr::cnst(f.into(), vec![]), args)
    }

    #[test]
    fn builtins() {
        assert_eq!(eval(&app("Nat.add", vec![nat(2), nat(3)])), "5");
        assert_eq!(eval(&app("Nat.sub", vec![nat(2), nat(3)])), "0");
        assert_eq!(eval(&app("Nat.div", vec![nat(7), nat(0)])), "0");
        assert_eq!(eval(&app("Nat.mod", vec![nat(7), nat(0)])), "7");
        assert_eq!(
            eval(&app("Nat.mul", vec![nat(u64::MAX), nat(u64::MAX)])),
            "340282366920938463426481119284349108225"
        );
        assert_eq!(eval(&app("Nat.beq", vec![nat(4), nat(4)])), "true");
        assert_eq!(
            eval(&app("Nat.succ", vec![nat(u64::MAX)])),
            "18446744073709551616"
        );
    }

    /// `Nat.rec` runs through its rules: `Nat.rec 0 (fun n ih => ih + 2) 5`.
    #[test]
    fn recursor() {
        use lee_core::expr::Binder;
        let nat_ty = Expr::cnst("Nat".into(), vec![]);
        let motive = Expr::lam(Binder::new("n"), nat_ty.clone(), nat_ty.clone());
        let step = Expr::lam(
            Binder::new("n"),
            nat_ty.clone(),
            Expr::lam(
                Binder::new("ih"),
                nat_ty.clone(),
                app("Nat.add", vec![Expr::bvar(0), nat(2)]),
            ),
        );
        let e = Expr::apps(
            Expr::cnst("Nat.rec".into(), vec![lee_core::Level::of_nat(1)]),
            [motive, nat(0), step, nat(5)],
        );
        assert_eq!(eval(&e), "10");
    }
}
