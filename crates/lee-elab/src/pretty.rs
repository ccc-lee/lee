//! Surface syntax for goals: `a + b = c` instead of
//! `Eq.{1} Nat (Add.add.{0} Nat instAddNat a b) c`. Only for display.

use crate::meta::Meta;
use lee_core::env::Environment;
use lee_core::expr::{BinderInfo, Expr, Kind};
use lee_core::level::Level;

pub struct Pretty<'m, 'e> {
    pub m: &'m Meta<'e>,
    pub env: &'e Environment,
    /// Names of locals, overriding their declared names.
    pub names: Vec<(u64, String)>,
    bound: Vec<String>,
}

fn infix(n: &str, nargs: usize) -> Option<(&'static str, u32, usize)> {
    // (symbol, precedence, number of leading arguments to skip)
    Some(match (n, nargs) {
        ("Eq", 3) => ("=", 50, 1),
        ("Ne", 3) => ("≠", 50, 1),
        ("HEq", 4) => ("≍", 50, 0),
        ("Add.add", 4) => ("+", 65, 2),
        ("Sub.sub", 4) => ("-", 65, 2),
        ("Mul.mul", 4) => ("*", 70, 2),
        ("Div.div", 4) => ("/", 70, 2),
        ("Mod.mod", 4) => ("%", 70, 2),
        ("Pow.pow", 4) => ("^", 75, 2),
        ("HAppend.hAppend", 6) => ("++", 65, 4),
        ("Append.append", 4) => ("++", 65, 2),
        ("LE.le", 4) => ("≤", 50, 2),
        ("LT.lt", 4) => ("<", 50, 2),
        ("BEq.beq", 4) => ("==", 50, 2),
        ("And", 2) => ("∧", 35, 0),
        ("Or", 2) => ("∨", 30, 0),
        ("Iff", 2) => ("↔", 20, 0),
        ("List.cons", 3) => ("::", 67, 1),
        _ => return None,
    })
}

impl<'m, 'e> Pretty<'m, 'e> {
    pub fn new(m: &'m Meta<'e>, env: &'e Environment) -> Self {
        Pretty {
            m,
            env,
            names: vec![],
            bound: vec![],
        }
    }

    pub fn show(&mut self, e: &Expr) -> String {
        let e = self.m.instantiate(e);
        self.go(&e, 0)
    }

    /// Parenthesized when the construct (precedence `own`) sits where
    /// precedence `ctx` is required.
    fn paren(s: String, ctx: u32, own: u32) -> String {
        if own < ctx {
            format!("({s})")
        } else {
            s
        }
    }

    fn fresh(&self, n: &str) -> String {
        let base = if n.is_empty() || n == "_" { "x" } else { n };
        let mut name = base.to_string();
        let mut i = 1;
        while self.bound.contains(&name) {
            name = format!("{base}_{i}");
            i += 1;
        }
        name
    }

    fn level(l: &Level) -> String {
        format!("{l:?}")
    }

    fn go(&mut self, e: &Expr, prec: u32) -> String {
        match e.kind() {
            Kind::BVar(i) => {
                let n = self.bound.len();
                match (*i as usize) < n {
                    true => self.bound[n - 1 - *i as usize].clone(),
                    false => format!("#{i}"),
                }
            }
            Kind::FVar(id) => {
                if let Some((_, n)) = self.names.iter().rev().find(|(i, _)| i == id) {
                    return n.clone();
                }
                match self.m.locals.get(id) {
                    Some(d) => d.name.to_string(),
                    None => format!("x{id}"),
                }
            }
            Kind::MVar(id) => format!("?m{id}"),
            Kind::Sort(l) => {
                if l.is_zero() {
                    "Prop".into()
                } else if *l == Level::succ(Level::Zero) {
                    "Type".into()
                } else {
                    format!("Sort {}", Self::level(l))
                }
            }
            Kind::Const(n, _) => n.to_string(),
            Kind::Nat(n) => format!("{n}"),
            Kind::Lam(..) => {
                let mut xs = Vec::new();
                let mut t = e.clone();
                while let Kind::Lam(b, _, body) = t.kind() {
                    let n = self.fresh(&b.name);
                    self.bound.push(n.clone());
                    xs.push(n);
                    t = body.clone();
                }
                let body = self.go(&t, 0);
                for _ in &xs {
                    self.bound.pop();
                }
                Self::paren(format!("fun {} => {body}", xs.join(" ")), prec, 1)
            }
            Kind::Pi(b, d, body) => {
                let ds = self.go(d, 26);
                if body.is_closed() || !uses_bvar0(body) {
                    self.bound.push("_".into());
                    let r = self.go(body, 25);
                    self.bound.pop();
                    // `¬p`
                    if matches!(body.kind(), Kind::Const(n, _) if &**n == "False") {
                        return Self::paren(format!("¬{}", self.go(d, 100)), prec, 40);
                    }
                    return Self::paren(format!("{ds} → {r}"), prec, 25);
                }
                let n = self.fresh(&b.name);
                self.bound.push(n.clone());
                let r = self.go(body, 0);
                self.bound.pop();
                let (l, rr) = match b.info {
                    BinderInfo::Implicit => ("{", "}"),
                    BinderInfo::Instance => ("[", "]"),
                    BinderInfo::Default => ("(", ")"),
                };
                Self::paren(format!("∀ {l}{n} : {ds}{rr}, {r}"), prec, 1)
            }
            Kind::Let(n, t, v, body) => {
                let ts = self.go(t, 0);
                let vs = self.go(v, 0);
                let n = self.fresh(n);
                self.bound.push(n.clone());
                let r = self.go(body, 0);
                self.bound.pop();
                Self::paren(format!("let {n} : {ts} := {vs}; {r}"), prec, 1)
            }
            Kind::Proj(s, i, x) => {
                let xs = self.go(x, 3);
                Self::paren(format!("{xs}.{s}.{i}"), prec, 2)
            }
            Kind::App(..) => self.app(e, prec),
        }
    }

    fn app(&mut self, e: &Expr, prec: u32) -> String {
        let (h, args) = e.unfold_apps();
        if let Kind::Const(n, _) = h.kind() {
            let n = n.to_string();
            if let Some((sym, p, skip)) = infix(&n, args.len()) {
                let right = matches!(sym, "∧" | "∨" | "::" | "^");
                let (lp, rp) = if right { (p + 1, p) } else { (p, p + 1) };
                let a = self.go(&args[skip], lp);
                let b = self.go(&args[skip + 1], rp);
                return Self::paren(format!("{a} {sym} {b}"), prec, p);
            }
            match (n.as_str(), args.len()) {
                ("OfNat.ofNat", 3) => return self.go(&args[1], prec),
                ("Membership.mem", 5) => {
                    let a = self.go(&args[4], 51);
                    let b = self.go(&args[3], 51);
                    return Self::paren(format!("{a} ∈ {b}"), prec, 50);
                }
                ("Not", 1) => return Self::paren(format!("¬{}", self.go(&args[0], 100)), prec, 40),
                ("List.nil", 1) => return "[]".into(),
                ("Exists", 2) => {
                    if let Kind::Lam(b, _, body) = args[1].kind() {
                        let x = self.fresh(&b.name);
                        self.bound.push(x.clone());
                        let r = self.go(body, 0);
                        self.bound.pop();
                        return Self::paren(format!("∃ {x}, {r}"), prec, 1);
                    }
                }
                _ => {}
            }
            // Explicit arguments only.
            let infos = self.binder_infos(&n);
            let mut parts = vec![n.clone()];
            for (i, a) in args.iter().enumerate() {
                if infos.get(i).copied().unwrap_or(BinderInfo::Default) == BinderInfo::Default {
                    parts.push(self.go(a, 1024));
                }
            }
            if parts.len() == 1 {
                return n;
            }
            return Self::paren(parts.join(" "), prec, 1023);
        }
        let mut parts = vec![self.go(&h, 1024)];
        for a in &args {
            parts.push(self.go(a, 1024));
        }
        Self::paren(parts.join(" "), prec, 1023)
    }

    fn binder_infos(&self, n: &str) -> Vec<BinderInfo> {
        let Some(d) = self.env.get(n) else {
            return vec![];
        };
        let mut out = Vec::new();
        let mut t = d.ty.clone();
        while let Kind::Pi(b, _, body) = t.kind() {
            out.push(b.info);
            t = body.clone();
        }
        out
    }
}

fn uses_bvar0(e: &Expr) -> bool {
    fn go(e: &Expr, k: u32) -> bool {
        if e.bvar_range() <= k {
            return false;
        }
        match e.kind() {
            Kind::BVar(i) => *i == k,
            Kind::App(f, a) => go(f, k) || go(a, k),
            Kind::Lam(_, d, b) | Kind::Pi(_, d, b) => go(d, k) || go(b, k + 1),
            Kind::Let(_, t, v, b) => go(t, k) || go(v, k) || go(b, k + 1),
            Kind::Proj(_, _, x) => go(x, k),
            _ => false,
        }
    }
    go(e, 0)
}
