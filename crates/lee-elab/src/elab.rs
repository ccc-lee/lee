//! Term elaboration: bidirectional, with implicit arguments, instance
//! search, numerals and notation.

use crate::meta::{beta, is_flex, MOrigin, Meta};

/// The types numerals take when nothing else decides, tried in order (as
/// in Lean): a decimal literal is a `Float`, so `1.5 + 1` is too; then a
/// whole number is a `Nat`.
const NUMERAL_DEFAULTS: [(&str, usize, &str); 2] =
    [("OfScientific", 1, "Float"), ("OfNat", 2, "Nat")];
use crate::State;
use lee_core::bignum::BigNat;
use lee_core::env::DeclKind;
use lee_core::expr::{BinderInfo, Expr, Kind};
use lee_core::level::{Level, Name};
use lee_syntax::ast::{self, Arg, ExprKind, Pos};
use std::collections::VecDeque;

#[derive(Debug, Clone)]
pub struct ElabError {
    pub pos: Pos,
    pub msg: String,
    /// An unbound name that may be bound automatically (header only).
    pub auto: Option<String>,
}

pub type EResult<T> = Result<T, ElabError>;

pub fn merr<T>(pos: Pos, r: Result<T, String>) -> EResult<T> {
    r.map_err(|msg| ElabError {
        pos,
        msg,
        auto: None,
    })
}

pub fn err<T>(pos: Pos, msg: impl Into<String>) -> EResult<T> {
    Err(ElabError {
        pos,
        msg: msg.into(),
        auto: None,
    })
}

/// An argument: syntax still to elaborate, or a term already elaborated.
#[derive(Clone)]
pub enum AArg<'s> {
    Syn(&'s ast::Expr),
    Done(Expr, Expr),
}

/// Structural recursion in progress (kernel mode).
#[derive(Clone)]
pub struct StructRec {
    pub motive: u64,
    /// (position, local) of the arguments that stay fixed in recursive calls
    pub fixed: Vec<(usize, Expr)>,
    pub idx_pos: Vec<usize>,
    pub rec_pos: usize,
    /// Arguments before the recursion argument that change in recursive
    /// calls: the motive takes them after it.
    pub vary: Vec<usize>,
}

#[derive(Clone)]
pub struct RecCtx {
    /// The recursive function as a local.
    pub frec: u64,
    /// Its leading parameters from `variable`: Lean fixes them in
    /// recursive calls (`f t` for `f m t`).
    pub fixed_vars: Vec<Expr>,
    pub full: Name,
    pub short: String,
    pub lparams: Vec<Name>,
    pub kernel: Option<StructRec>,
    pub wf: Option<WfRec>,
}

/// Well-founded recursion on a measure: a call `f ys` becomes
/// `ih (m ys) (proof of m ys < k) ys rfl`.
#[derive(Clone)]
pub struct WfRec {
    pub ih: Expr,
    /// `fun xs => m xs`.
    pub mlam: Expr,
    pub nargs: usize,
    pub decreasing: Option<Vec<ast::Tactic>>,
}

pub struct PendingBy {
    pub hole: Expr,
    pub ty: Expr,
    pub tacs: Vec<ast::Tactic>,
    pub live: Vec<u64>,
    pub scope: Vec<(String, Expr)>,
    pub pos: Pos,
}

pub struct PendingInst {
    pub hole: Expr,
    pub ty: Expr,
    pub ctx: Vec<u64>,
    pub pos: Pos,
}

/// The receiver of field notation `x.f`: `x` and its type's head.
pub type Recv = Option<(Expr, Name)>;

pub struct Elab<'a> {
    pub m: Meta<'a>,
    pub st: &'a State,
    /// Names in scope, innermost last.
    pub scope: Vec<(String, Expr)>,
    pub lparams: Vec<Name>,
    /// Header mode: unbound short names may become implicit arguments.
    pub auto_bound: bool,
    /// Header mode: unknown universe names become parameters.
    pub auto_univ: bool,
    pub pending_inst: Vec<PendingInst>,
    pub rec: Option<RecCtx>,
    /// Elaborate for the back end: recursive calls stay calls.
    pub runtime: bool,
    pub decl_pos: Pos,
    /// Set while the matcher looks for a variable whose cases are all
    /// impossible.
    pub absurd_try: bool,
    /// While a tactic elaborates a term: the holes it leaves, as goals.
    pub tac_holes: Option<Vec<(Option<usize>, crate::tactic::Goal)>>,
    /// `cases` on an indexed family: unreachable arms are not errors.
    pub allow_redundant: bool,
    /// `simp` discharges a rule's premises; `rw` makes them side goals.
    pub rw_discharge: bool,
    /// `split`: the name of the split `if`'s instance in scope.
    pub split_inst: Option<String>,
    /// Definitions whose equations are in use (`simp [f]`, `rw [f]`).
    pub eq_defs: Vec<Name>,
    /// `x@p` patterns met while building a `def`'s equations.
    pub as_lets: std::cell::RefCell<Vec<(String, ast::Expr)>>,
    /// The rule being rewritten with is a `↔` used without `propext`: it
    /// applies only to a whole goal or hypothesis (`Iff.mpr`, `Iff.mp`).
    pub rw_iff: bool,
    /// `rw` retrying with the goal's proof arguments set aside.
    pub rw_mask: bool,
    /// How many `check`/`elab` calls are in progress.
    pub term_depth: usize,
    /// `by` blocks inside a term whose goals still had holes: they run when
    /// the outermost term is done, as in Lean.
    pub pending_by: Vec<PendingBy>,
    /// `synth` was called on a goal whose out-arguments are its own holes.
    pub synth_out_fresh: bool,
    pub rw_side: Vec<crate::tactic::Goal>,
    /// The last `omega` problem's rows `d₀ + Σ dⱼ xⱼ ≤ 0`, for branching.
    pub omega_rows: Vec<Vec<i128>>,
    /// Inside `omega`'s search for pinned variables (no nested search).
    pub omega_pinning: bool,
    /// Termination goals of well-founded calls, proved after the body.
    pub wf_pending: Vec<(crate::tactic::Goal, Option<Vec<ast::Tactic>>, Pos)>,
    /// `omega`: the disequalities of the context.
    pub omega_nes: Vec<(Expr, Expr, Expr)>,
    /// Disjunctions `omega` has already split (and how deep it is).
    pub omega_split: Vec<u64>,
    /// `omega` is splitting on the signs of `Int` atoms.
    pub omega_signs: bool,
    /// 0 outside `omega`; 1 while it uses the `Nat` facts alone; 2 with
    /// the `Int` facts too.
    pub omega_phase: u8,
    /// The ordered ring `linarith` works over: `Rat` or `Int`.
    pub lin_ty: &'static str,
    /// The carrier of `linarith` (`Rat`, `Int`, or a `LinOrdRing` type),
    /// and for the last, the arguments its `LinOrdRing.lin_*` lemmas take
    /// first (the type and its instances).
    pub lin_rty: Expr,
    pub lin_pre: Vec<Expr>,
    /// The carrier's `Inv`, `Div` and `OrderedField` instances, when it is a
    /// field (`t / k` atoms then get `t / k * k = t`, leemath #34).
    pub lin_field: Vec<Expr>,
    /// Proving `0 < k` for such an atom: no further division facts.
    pub lin_in_div: bool,
    /// `nlinarith`: add products of pairs of facts.
    pub lin_nl: bool,
}

pub fn is_auto_bound_name(s: &str) -> bool {
    let mut cs = s.chars();
    let Some(c) = cs.next() else { return false };
    if !(c.is_alphabetic()) {
        return false;
    }
    cs.all(|d| d.is_ascii_digit() || d == '\'' || ('₀'..='₉').contains(&d))
}

/// Can this argument wait until the function's result type is known?
fn postponable(e: &ast::Expr) -> bool {
    match &e.kind {
        ExprKind::Num(_)
        | ExprKind::Hole
        | ExprKind::Anon(_)
        | ExprKind::DotIdent(_)
        | ExprKind::LamMatch(_) => true,
        ExprKind::StructInst(_, _, None) => true,
        ExprKind::Lam(bs, _) => bs.iter().any(|b| b.ty.is_none()),
        ExprKind::App(f, _) => matches!(f.kind, ExprKind::DotIdent(_)),
        ExprKind::Match(..)
        | ExprKind::If(..)
        | ExprKind::IfH(..)
        | ExprKind::List(_)
        | ExprKind::By(_) => true,
        ExprKind::Subst(..) => true,
        _ => false,
    }
}

/// The edit distance between `a` and `b` (a swap of two neighbours is one
/// edit), or `None` when over `max`.
fn edit_distance(a: &str, b: &str, max: usize) -> Option<usize> {
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    if a.len().abs_diff(b.len()) > max {
        return None;
    }
    let mut d = vec![vec![0usize; b.len() + 1]; a.len() + 1];
    for (i, row) in d.iter_mut().enumerate() {
        row[0] = i;
    }
    for (j, x) in d[0].iter_mut().enumerate() {
        *x = j;
    }
    for i in 1..=a.len() {
        for j in 1..=b.len() {
            let cost = usize::from(a[i - 1] != b[j - 1]);
            let mut v = (d[i - 1][j - 1] + cost)
                .min(d[i - 1][j] + 1)
                .min(d[i][j - 1] + 1);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                v = v.min(d[i - 2][j - 2] + 1);
            }
            d[i][j] = v;
        }
    }
    (d[a.len()][b.len()] <= max).then_some(d[a.len()][b.len()])
}

impl<'a> Elab<'a> {
    /// ` (did you mean `x`?)` for an unknown name: locals and global names
    /// (by their last component, or in full) a few edits away.
    fn did_you_mean(&self, n: &str) -> String {
        let max = (n.chars().count() / 3).clamp(1, 3);
        let mut best: Vec<(usize, usize, String)> = Vec::new();
        let mut consider = |cand: &str, key: &str, rank: usize| {
            if cand.contains('✝') || key == n {
                return;
            }
            if let Some(d) = edit_distance(n, key, max) {
                if !best.iter().any(|(_, _, c)| c == cand) {
                    best.push((d, rank, cand.to_string()));
                }
            }
        };
        for (x, _) in self.scope.iter().rev() {
            consider(x, x, 0);
        }
        for g in self.st.env.order() {
            let g: &str = g;
            let last = g.rsplit('.').next().unwrap_or(g);
            // Not the generated ones (`match_1`, `rec`, `brecOn`, `_private`).
            if last.starts_with('_')
                || last.starts_with("match_")
                || last == "rec"
                || last == "brecOn"
                || last == "below"
                || last == "casesOn"
                || last == "noConfusion"
            {
                continue;
            }
            consider(g, last, 1);
            if g.contains('.') {
                consider(g, g, 1);
            }
        }
        Self::help(best)
    }

    /// ` (did you mean `NS.x`?)` for a missing `NS.f`: names in the
    /// namespaces a few edits away from `f`.
    fn did_you_mean_in(&self, nss: &[String], f: &str) -> String {
        let max = (f.chars().count() / 3).clamp(1, 3);
        let mut best: Vec<(usize, usize, String)> = Vec::new();
        for g in self.st.env.order() {
            let g: &str = g;
            for ns in nss {
                if let Some(last) = g
                    .strip_prefix(ns.as_str())
                    .and_then(|r| r.strip_prefix('.'))
                {
                    if last.contains('.') || last.starts_with('_') || last.starts_with("match_") {
                        continue;
                    }
                    if let Some(d) = edit_distance(f, last, max) {
                        best.push((d, 0, g.to_string()));
                    }
                }
            }
        }
        Self::help(best)
    }

    fn help(mut best: Vec<(usize, usize, String)>) -> String {
        best.sort_by(|a, b| (a.0, a.1, a.2.len(), &a.2).cmp(&(b.0, b.1, b.2.len(), &b.2)));
        best.dedup_by(|a, b| a.2 == b.2);
        let names: Vec<String> = best
            .iter()
            .take(3)
            .map(|(_, _, c)| format!("`{c}`"))
            .collect();
        match names.len() {
            0 => String::new(),
            1 => format!("\nhelp: did you mean {}?", names[0]),
            _ => format!("\nhelp: did you mean one of {}?", names.join(", ")),
        }
    }

    pub fn new(st: &'a State, unfold: Vec<Name>, pos: Pos) -> Self {
        Elab {
            m: Meta::new(&st.env, unfold),
            st,
            scope: vec![],
            lparams: vec![],
            auto_bound: false,
            auto_univ: false,
            pending_inst: vec![],
            rec: None,
            runtime: false,
            decl_pos: pos,
            absurd_try: false,
            tac_holes: None,
            allow_redundant: false,
            rw_discharge: false,
            split_inst: None,
            eq_defs: Vec::new(),
            as_lets: std::cell::RefCell::new(Vec::new()),
            rw_iff: false,
            rw_mask: false,
            term_depth: 0,
            pending_by: Vec::new(),
            synth_out_fresh: false,
            rw_side: Vec::new(),
            omega_rows: Vec::new(),
            omega_pinning: false,
            wf_pending: Vec::new(),
            omega_nes: Vec::new(),
            omega_split: Vec::new(),
            omega_signs: false,
            omega_phase: 0,
            lin_ty: "Rat",
            lin_rty: Expr::cnst("Rat".into(), vec![]),
            lin_pre: Vec::new(),
            lin_field: Vec::new(),
            lin_in_div: false,
            lin_nl: false,
        }
    }

    /// A term in surface syntax, for messages.
    pub fn show(&self, e: &Expr) -> String {
        self.pp(e)
    }

    pub fn whnf(&mut self, e: &Expr, pos: Pos) -> EResult<Expr> {
        let r = self.m.whnf(e);
        merr(pos, r)
    }
    pub fn infer(&mut self, e: &Expr, pos: Pos) -> EResult<Expr> {
        let r = self.m.infer(e);
        merr(pos, r)
    }
    pub fn defeq(&mut self, a: &Expr, b: &Expr, pos: Pos) -> EResult<bool> {
        let r = self.m.is_def_eq(a, b);
        merr(pos, r)
    }

    /// Unifies, or reports a type mismatch for `what`.
    pub fn expect_type(&mut self, what: &Expr, got: &Expr, want: &Expr, pos: Pos) -> EResult<()> {
        let mk = self.m.mark();
        if self.defeq(got, want, pos)? {
            return Ok(());
        }
        self.m.rollback(mk);
        err(
            pos,
            format!(
                "type mismatch\n  {}\nhas type\n  {}\nbut is expected to have type\n  {}",
                self.show(what),
                self.show(got),
                self.show(want)
            ),
        )
    }

    pub fn push_scope_local(
        &mut self,
        name: &str,
        ty: Expr,
        val: Option<Expr>,
        info: BinderInfo,
    ) -> Expr {
        if self.st.goal_log.borrow().is_some() && self.st.importing.is_empty() {
            let shown = self.show(&self.m.instantiate(&ty));
            let line = self.m.cur_pos.0;
            self.st
                .local_log
                .borrow_mut()
                .push((line, name.to_string(), shown));
        }
        let x = self.m.push_local(name, ty, val, info);
        self.scope.push((name.to_string(), x.clone()));
        x
    }

    pub fn pop_scope_local(&mut self, n: usize) {
        self.m.pop_locals(n);
        let k = self.scope.len() - n;
        self.scope.truncate(k);
    }

    // ---- levels -------------------------------------------------------------

    pub fn elab_level(&mut self, l: &ast::Level, pos: Pos) -> EResult<Level> {
        Ok(match l {
            ast::Level::Num(n) => Level::of_nat(*n),
            ast::Level::Hole => self.m.new_level_mvar(),
            ast::Level::Succ(a, k) => {
                let mut r = self.elab_level(a, pos)?;
                for _ in 0..*k {
                    r = Level::succ(r);
                }
                r
            }
            ast::Level::Max(a, b) => Level::max(self.elab_level(a, pos)?, self.elab_level(b, pos)?),
            ast::Level::IMax(a, b) => {
                Level::imax(self.elab_level(a, pos)?, self.elab_level(b, pos)?)
            }
            ast::Level::Name(n) => {
                if self.lparams.iter().any(|p| &**p == n.as_str()) {
                    Level::param(n)
                } else if self.auto_univ {
                    self.lparams.push(n.as_str().into());
                    Level::param(n)
                } else {
                    return err(pos, format!("unknown universe `{n}`"));
                }
            }
        })
    }

    // ---- the entry points ------------------------------------------------------

    /// Elaborates `e` against `expected`; returns the term.
    pub fn check(&mut self, e: &ast::Expr, expected: &Expr) -> EResult<Expr> {
        self.term_depth += 1;
        let r = self.check_inner(e, expected);
        self.term_depth -= 1;
        self.term_done(r)
    }

    /// The end of a term: at the outermost one, the `by` blocks it put off.
    fn term_done<T>(&mut self, r: EResult<T>) -> EResult<T> {
        if self.term_depth > 0 || self.pending_by.is_empty() {
            return r;
        }
        let pend = std::mem::take(&mut self.pending_by);
        let r = r?;
        self.run_pending_by(pend)?;
        Ok(r)
    }

    /// Runs `by` blocks that were put off until their goals were known.
    pub fn run_pending_by(&mut self, pend: Vec<PendingBy>) -> EResult<()> {
        for p in pend {
            let saved = (self.m.live.clone(), self.scope.clone());
            self.m.live = p.live.clone();
            self.scope = p.scope.clone();
            let ty = self.m.instantiate(&p.ty);
            let mut goals = vec![crate::tactic::Goal {
                hole: p.hole.clone(),
                ty,
                live: p.live,
                scope: p.scope,
            }];
            let out = self.run_tacs(&p.tacs, &mut goals);
            self.m.live = saved.0;
            self.scope = saved.1;
            out?;
            if !goals.is_empty() {
                return err(
                    p.pos,
                    format!("unsolved goals\n{}", self.show_goals(&goals)),
                );
            }
        }
        Ok(())
    }

    fn check_inner(&mut self, e: &ast::Expr, expected: &Expr) -> EResult<Expr> {
        // Implicit lambdas: `fun x => ...` against `{α : Type} → ...`.
        let opts_out = matches!(
            &e.kind,
            ExprKind::Explicit(..) | ExprKind::Hole | ExprKind::NamedHole(_)
        ) || matches!(&e.kind, ExprKind::Lam(bs, _) if bs.first().is_some_and(|b| b.kind != ast::BinderKind::Explicit))
            // `by intro x …` names the implicit binders itself (as in Lean,
            // where a tactic block never gets implicit lambdas).
            || matches!(&e.kind, ExprKind::By(ts) if ts.first().is_some_and(|t| matches!(t.kind, ast::TacticKind::Intro(_) | ast::TacticKind::Intros)));
        if !opts_out {
            let w = self.whnf(expected, e.pos)?;
            if let Kind::Pi(b, dom, body) = w.kind() {
                if b.info != BinderInfo::Default {
                    let x = self
                        .m
                        .push_local_m(&b.name, dom.clone(), None, b.info, b.mult);
                    let r = self.check(e, &body.instantiate1(&x));
                    let r = r.map(|t| self.m.mk_lam(std::slice::from_ref(&x), t));
                    self.m.pop_locals(1);
                    return r;
                }
            }
        }
        let (t, ty) = self.elab(e, Some(expected))?;
        if let Some(c) = self.coerce(&t, &ty, expected, e.pos)? {
            return Ok(c);
        }
        self.expect_type(&t, &ty, expected, e.pos)?;
        Ok(t)
    }

    /// Coercions, tried when `got` is not `want`: a decidable proposition
    /// where a `Bool` is expected becomes `decide p`.
    fn coerce(&mut self, t: &Expr, got: &Expr, want: &Expr, pos: Pos) -> EResult<Option<Expr>> {
        let mk = self.m.mark();
        if self.defeq(got, want, pos)? {
            self.m.rollback(mk);
            return Ok(None);
        }
        self.m.rollback(mk);
        if self.st.env.get("decide").is_none() {
            return Ok(None);
        }
        let g = self.whnf(got, pos)?;
        let w = self.whnf(want, pos)?;
        let is_prop = matches!(g.kind(), Kind::Sort(l) if l.is_zero());
        let is_bool = matches!(w.kind(), Kind::Const(n, _) if &**n == "Bool");
        if is_prop && is_bool {
            let dec = Expr::app(Expr::cnst("Decidable".into(), vec![]), t.clone());
            // Solved with the other pending instances.
            let inst = self.m.new_mvar(dec.clone(), MOrigin::Instance);
            self.pending_inst.push(PendingInst {
                hole: inst.clone(),
                ty: dec,
                ctx: self.m.live.clone(),
                pos,
            });
            self.synthesize(false)?;
            return Ok(Some(Expr::apps(
                Expr::cnst("decide".into(), vec![]),
                [t.clone(), inst],
            )));
        }
        // `(n : R)` for `n : Nat` or `n : Int`: `NatCast.natCast n`,
        // `IntCast.intCast n`, as in Lean.
        let from = g.const_name().map(|n| n.to_string());
        let cast = match from.as_deref() {
            Some("Nat") => Some(("NatCast", "NatCast.natCast")),
            Some("Int") => Some(("IntCast", "IntCast.intCast")),
            _ => None,
        };
        if let Some((class, method)) = cast {
            let rigid = matches!(w.head().kind(), Kind::Const(..) | Kind::FVar(..));
            if self.st.env.get(class).is_some() && !is_flex(&w) && rigid {
                let sort = self.infer(&w, pos)?;
                let sort = self.whnf(&sort, pos)?;
                if let Kind::Sort(lee_core::level::Level::Succ(u)) = sort.kind() {
                    let u = (**u).clone();
                    let goal = Expr::app(Expr::cnst(class.into(), vec![u.clone()]), want.clone());
                    let live = self.m.live.clone();
                    if let Some(inst) = self.synth(&goal, &live, 0, pos)? {
                        return Ok(Some(Expr::apps(
                            Expr::cnst(method.into(), vec![u]),
                            [want.clone(), inst, t.clone()],
                        )));
                    }
                }
            }
        }
        Ok(None)
    }

    pub fn elab_type(&mut self, e: &ast::Expr) -> EResult<Expr> {
        let (t, ty) = self.elab(e, None)?;
        let w = self.whnf(&ty, e.pos)?;
        match w.kind() {
            Kind::Sort(_) => Ok(t),
            _ => {
                if is_flex(&w) {
                    let l = self.m.new_level_mvar();
                    if self.defeq(&w, &Expr::sort(l), e.pos)? {
                        return Ok(t);
                    }
                }
                err(
                    e.pos,
                    format!(
                        "type expected, got `{}` : `{}`",
                        self.show(&t),
                        self.show(&ty)
                    ),
                )
            }
        }
    }

    /// Elaborates `e`, using `expected` as a hint; returns the term and its type.
    pub fn elab(&mut self, e: &ast::Expr, expected: Option<&Expr>) -> EResult<(Expr, Expr)> {
        self.term_depth += 1;
        let r = self.elab_inner(e, expected);
        self.term_depth -= 1;
        self.term_done(r)
    }

    fn elab_inner(&mut self, e: &ast::Expr, expected: Option<&Expr>) -> EResult<(Expr, Expr)> {
        self.m.cur_pos = (e.pos.line, e.pos.col);
        let pos = e.pos;
        match &e.kind {
            ExprKind::Ident(..) | ExprKind::Explicit(..) | ExprKind::DotIdent(_) => {
                self.elab_app(e, vec![], vec![], expected)
            }
            ExprKind::App(f, args) => {
                if let ExprKind::Ident(n, None) = &f.kind {
                    let arms = if self.lookup_local(n).is_none() {
                        self.st.inline_arms.borrow().get(n.as_str()).cloned()
                    } else {
                        None
                    };
                    if let Some(arms) = arms {
                        let xs: Vec<ast::Expr> = args
                            .iter()
                            .filter_map(|a| match a {
                                Arg::Pos(x) => Some(x.clone()),
                                Arg::Named(..) => None,
                            })
                            .collect();
                        if xs.len() == args.len()
                            && arms.first().is_some_and(|a| a.pats.len() == xs.len())
                        {
                            let m = ast::Expr {
                                pos,
                                kind: ExprKind::Match(xs, None, arms),
                            };
                            // While a helper is expanded no helper is: a
                            // helper calling itself is not inlined forever.
                            let saved = self.st.inline_arms.take();
                            let r = self.elab_inner(&m, expected);
                            *self.st.inline_arms.borrow_mut() = saved;
                            return r;
                        }
                    }
                }
                let mut pos_args = Vec::new();
                let mut named = Vec::new();
                for a in args {
                    match a {
                        Arg::Pos(x) => pos_args.push(AArg::Syn(x)),
                        Arg::Named(n, x) => named.push((n.clone(), AArg::Syn(x))),
                    }
                }
                self.elab_app(f, pos_args, named, expected)
            }
            ExprKind::Proj(..) => self.elab_app(e, vec![], vec![], expected),
            ExprKind::Num(n) => {
                let n = BigNat::parse(n).unwrap();
                self.elab_num(n, expected, pos)
            }
            ExprKind::Str(text) => Ok((string_lit(text), Expr::cnst("String".into(), vec![]))),
            ExprKind::Char(c) => Ok((char_lit(*c), Expr::cnst("Char".into(), vec![]))),
            ExprKind::Interp(parts) => {
                let e2 = crate::sugar::desugar_interp(parts, pos);
                self.elab(&e2, expected)
            }
            ExprKind::Sort(l) => {
                let l = self.elab_level(l, pos)?;
                Ok((Expr::sort(l.clone()), Expr::sort(Level::succ(l))))
            }
            ExprKind::Type(l) => {
                let l = match l {
                    Some(l) => self.elab_level(l, pos)?,
                    None => Level::Zero,
                };
                let s = Level::succ(l);
                Ok((Expr::sort(s.clone()), Expr::sort(Level::succ(s))))
            }
            ExprKind::Prop => Ok((Expr::prop(), Expr::sort(Level::of_nat(1)))),
            ExprKind::Hole | ExprKind::NamedHole(_) => {
                let ty = match expected {
                    Some(t) => t.clone(),
                    None => self.m.new_type_mvar(),
                };
                let origin = match &e.kind {
                    ExprKind::NamedHole(n) => MOrigin::Named(n.clone()),
                    _ => MOrigin::Hole,
                };
                let h = self.m.new_mvar(ty.clone(), origin);
                if let (Some(v), ExprKind::NamedHole(_)) = (self.tac_holes.as_mut(), &e.kind) {
                    v.push((
                        None,
                        crate::tactic::Goal {
                            hole: h.clone(),
                            ty: ty.clone(),
                            live: self.m.live.clone(),
                            scope: self.scope.clone(),
                        },
                    ));
                }
                Ok((h, ty))
            }
            ExprKind::Lam(bs, body) => self.elab_lambda(bs, body, expected, pos),
            ExprKind::LamMatch(arms) => {
                let Some(exp) = expected else {
                    return err(pos, "`fun | ...` needs a known expected type");
                };
                let k = arms[0].pats.len();
                let mut xs = Vec::new();
                let mut ty = exp.clone();
                for i in 0..k {
                    let w = self.whnf(&ty, pos)?;
                    let Kind::Pi(b, dom, body) = w.kind() else {
                        return err(pos, format!("`fun` with {k} patterns, but the expected type `{}` takes {i} arguments", self.show(exp)));
                    };
                    let x = self.m.push_local_m(
                        &format!("{}✝", b.name),
                        dom.clone(),
                        None,
                        b.info,
                        b.mult,
                    );
                    ty = body.instantiate1(&x);
                    xs.push(x);
                }
                let body = self.elab_match_on(xs.clone(), arms, &ty, pos)?;
                let r = self.m.mk_lam(&xs, body);
                self.m.pop_locals(k);
                Ok((r, exp.clone()))
            }
            ExprKind::Pi(bs, body) => {
                let mut xs = Vec::new();
                for b in bs {
                    let ty = match &b.ty {
                        Some(t) => self.elab_type(t)?,
                        None => self.m.new_type_mvar(),
                    };
                    xs.push({
                        let x = self.push_scope_local(&b.name, ty, None, binder_info(b.kind));
                        self.m.set_mult(&x, crate::elab::mult_of(b.mult));
                        x
                    });
                }
                let r = self.elab_type(body);
                let n = xs.len();
                let r = r.map(|t| self.m.mk_pi(&xs, t));
                self.pop_scope_local(n);
                let t = r?;
                let ty = self.infer(&t, pos)?;
                Ok((t, ty))
            }
            ExprKind::Arrow(a, b) => {
                let a = self.elab_type(a)?;
                let x = self.m.push_local("a", a, None, BinderInfo::Default);
                let r = self.elab_type(b);
                let r = r.map(|t| self.m.mk_pi(std::slice::from_ref(&x), t));
                self.m.pop_locals(1);
                let t = r?;
                let ty = self.infer(&t, pos)?;
                Ok((t, ty))
            }
            // A `let` from a `notation` (its type is the sentinel
            // `✝notation`): the value is substituted, as if the operands
            // had been written in the body.
            ExprKind::Let(name, bs, Some(ty), val, body)
                if bs.is_empty()
                    && matches!(&ty.kind, ExprKind::Ident(n, None) if n == "✝notation") =>
            {
                let (v, vty) = self.elab(val, None)?;
                let x = self.push_scope_local(name, vty, Some(v.clone()), BinderInfo::Default);
                let r = self.elab(body, expected);
                self.pop_scope_local(1);
                let (b, bty) = r?;
                let id = Meta::fvar_id(&x);
                let b = b.abstract_fvars(&[id]).instantiate1(&v);
                let bty = self.m.instantiate(&bty);
                let bty = if bty.mentions_fvar(id) {
                    bty.abstract_fvars(&[id]).instantiate1(&v)
                } else {
                    bty
                };
                Ok((b, bty))
            }
            ExprKind::Let(name, bs, ty, val, body) => {
                let (v, vty) = if bs.is_empty() {
                    match ty {
                        Some(t) => {
                            let t = self.elab_type(t)?;
                            (self.check(val, &t)?, t)
                        }
                        None => {
                            let (v, vty) = self.elab(val, None)?;
                            self.default_let_numerals(&vty)?;
                            (v, vty)
                        }
                    }
                } else {
                    let lam = ast::Expr {
                        pos: val.pos,
                        kind: ExprKind::Lam(
                            bs.clone(),
                            match ty {
                                Some(t) => Box::new(ast::Expr {
                                    pos: val.pos,
                                    kind: ExprKind::Ascribe(val.clone(), t.clone()),
                                }),
                                None => val.clone(),
                            },
                        ),
                    };
                    self.elab(&lam, None)?
                };
                let x =
                    self.push_scope_local(name, vty.clone(), Some(v.clone()), BinderInfo::Default);
                let r = self.elab(body, expected);
                self.pop_scope_local(1);
                let (b, bty) = r?;
                let id = Meta::fvar_id(&x);
                let body_abs = b.abstract_fvars(&[id]);
                let t = Expr::let_(name.as_str().into(), vty, v.clone(), body_abs);
                // Substitute the value only where the variable occurs: an
                // unsolved type with the variable in its spine would otherwise
                // nest the values of a chain of lets, exponentially.
                let bty = self.m.instantiate(&bty);
                let bty = if bty.mentions_fvar(id) {
                    bty.abstract_fvars(&[id]).instantiate1(&v)
                } else {
                    bty
                };
                Ok((t, bty))
            }
            ExprKind::LetPat(p, val, body) => {
                let (v, vty) = self.elab(val, None)?;
                let Some(exp) = expected.cloned() else {
                    return err(pos, "`let ⟨..⟩ :=` needs a known expected type");
                };
                let x = self.m.push_local("x✝", vty, None, BinderInfo::Default);
                let arm = ast::Arm {
                    pats: vec![p.clone()],
                    rhs: (**body).clone(),
                    pos,
                };
                let r = self.elab_match_on(vec![x.clone()], std::slice::from_ref(&arm), &exp, pos);
                let r = r.map(|t| self.m.mk_lam(std::slice::from_ref(&x), t));
                self.m.pop_locals(1);
                Ok((Expr::app(r?, v), exp))
            }
            ExprKind::Have(name, ty, val, body) => {
                let t = self.elab_type(ty)?;
                let v = self.check(val, &t)?;
                let n = name.clone().unwrap_or_else(|| "this".into());
                let x = self.push_scope_local(&n, t.clone(), None, BinderInfo::Default);
                let r = self.elab(body, expected);
                let r = r.map(|(b, bty)| (self.m.mk_lam(std::slice::from_ref(&x), b), bty));
                self.pop_scope_local(1);
                let (f, bty) = r?;
                let id = Meta::fvar_id(&x);
                let bty = bty.abstract_fvars(&[id]).instantiate1(&v);
                Ok((Expr::app(f, v), bty))
            }
            ExprKind::Show(ty, val) => {
                let t = self.elab_type(ty)?;
                let v = self.check(val, &t)?;
                Ok((v, t))
            }
            ExprKind::Ascribe(val, ty) => {
                let t = self.elab_type(ty)?;
                let v = self.check(val, &t)?;
                Ok((v, t))
            }
            ExprKind::If(c, t, f) => self.elab_if(None, c, t, f, expected, pos),
            ExprKind::IfH(h, c, t, f) => self.elab_if(Some(h), c, t, f, expected, pos),
            ExprKind::Match(discrs, _, arms) => {
                // Without an expected type the arms decide it: a
                // non-dependent match whose type is a metavariable.
                let exp = match expected.cloned() {
                    Some(e) => e,
                    None => self.m.new_type_mvar(),
                };
                let r = self.elab_match(discrs, arms, &exp, pos)?;
                let exp = self.m.instantiate(&exp);
                Ok((r, exp))
            }
            ExprKind::Anon(items) => self.elab_anon(items, expected, pos),
            ExprKind::StructInst(base, fields, ty) => {
                self.elab_struct_inst(base.as_deref(), fields, ty.as_deref(), expected, pos)
            }
            ExprKind::BinOp(op, a, b) => self.elab_binop(op, a, b, expected, pos),
            ExprKind::UnOp(op, a) => {
                let f = match *op {
                    "¬" => "Not",
                    "!" => "not",
                    "-" => "Neg.neg",
                    _ => return err(pos, format!("unknown operator `{op}`")),
                };
                let f = format!("_root_.{f}");
                self.elab_named_app(&f, vec![AArg::Syn(a)], expected, pos)
            }
            ExprKind::Exists(bs, body) => {
                // ∃ x y, p  =  Exists (fun x => Exists (fun y => p))
                let mut r = (**body).clone();
                for b in bs.iter().rev() {
                    let lam = ast::Expr {
                        pos,
                        kind: ExprKind::Lam(vec![b.clone()], Box::new(r)),
                    };
                    r = ast::Expr {
                        pos,
                        kind: ExprKind::App(
                            Box::new(ast::Expr {
                                pos,
                                kind: ExprKind::Ident("Exists".into(), None),
                            }),
                            vec![Arg::Pos(lam)],
                        ),
                    };
                }
                self.elab(&r, expected)
            }
            ExprKind::List(items) => {
                // The element type first, from the expected type when known;
                // then the items, those that need it known last.
                let u = self.m.new_level_mvar();
                let alpha = self
                    .m
                    .new_mvar(Expr::sort(Level::succ(u.clone())), MOrigin::Natural);
                let list_ty = Expr::app(Expr::cnst("List".into(), vec![u.clone()]), alpha.clone());
                if let Some(exp) = expected {
                    let mk = self.m.mark();
                    if !self.defeq(&list_ty, exp, pos)? {
                        self.m.rollback(mk);
                    }
                }
                let mut vals: Vec<Option<Expr>> = vec![None; items.len()];
                for pass in 0..2 {
                    for (i, it) in items.iter().enumerate() {
                        if vals[i].is_none() && (pass == 1 || !postponable(it)) {
                            let a = self.m.instantiate(&alpha);
                            vals[i] = Some(self.check(it, &a)?);
                        }
                    }
                }
                let nil = Expr::app(
                    Expr::cnst("List.nil".into(), vec![u.clone()]),
                    alpha.clone(),
                );
                let r = vals.into_iter().rev().fold(nil, |acc, v| {
                    Expr::apps(
                        Expr::cnst("List.cons".into(), vec![u.clone()]),
                        [alpha.clone(), v.unwrap(), acc],
                    )
                });
                Ok((r, list_ty))
            }
            ExprKind::Tuple(items) => {
                let mut it = items.iter().rev();
                let mut r = it.next().unwrap().clone();
                for x in it {
                    r = ast::Expr {
                        pos: x.pos,
                        kind: ExprKind::App(
                            Box::new(ast::Expr {
                                pos: x.pos,
                                kind: ExprKind::Ident("Prod.mk".into(), None),
                            }),
                            vec![Arg::Pos(x.clone()), Arg::Pos(r)],
                        ),
                    };
                }
                self.elab(&r, expected)
            }
            ExprKind::Do(stmts) => {
                let e2 = crate::sugar::desugar_do(stmts, pos)?;
                self.elab(&e2, expected)
            }
            ExprKind::Cdot => err(pos, "`·` is only allowed inside parentheses"),
            ExprKind::Lift(_) => err(pos, "`(← e)` is only allowed in a `do` block's statements"),
            ExprKind::By(tacs) => self.elab_by(tacs, expected, pos),
            ExprKind::TacHole(i) => {
                let Some(ty) = expected.cloned() else {
                    return err(pos, "internal: a tactic hole needs a type");
                };
                let h = self.m.new_mvar(ty.clone(), MOrigin::Natural);
                if let Some(v) = self.tac_holes.as_mut() {
                    v.push((
                        Some(*i),
                        crate::tactic::Goal {
                            hole: h.clone(),
                            ty: ty.clone(),
                            live: self.m.live.clone(),
                            scope: self.scope.clone(),
                        },
                    ));
                }
                Ok((h, ty))
            }
            ExprKind::Subst(h, e2) => self.elab_subst(h, e2, expected, pos),
        }
    }

    /// `h ▸ e`: rewrite the type of `e` with `h : a = b`.
    fn elab_subst(
        &mut self,
        h: &ast::Expr,
        e: &ast::Expr,
        expected: Option<&Expr>,
        pos: Pos,
    ) -> EResult<(Expr, Expr)> {
        let Some(exp) = expected.cloned() else {
            return err(pos, "`▸` needs a known expected type");
        };
        let (hv, hty) = self.elab(h, None)?;
        let w = self.whnf(&hty, pos)?;
        let (hd, args) = w.unfold_apps();
        if hd.const_name().map(|n| &**n) != Some("Eq") || args.len() != 3 {
            return err(
                h.pos,
                format!("`▸` needs an equation, got `{}`", self.show(&hty)),
            );
        }
        let ls = match hd.kind() {
            Kind::Const(_, ls) => ls.to_vec(),
            _ => unreachable!(),
        };
        let (alpha, a, b) = (args[0].clone(), args[1].clone(), args[2].clone());
        let exp_i = self.m.instantiate(&exp);
        // motive x = expected with b replaced by x; then e : motive a
        for (from, to, proof) in [
            (b.clone(), a.clone(), None),
            (a.clone(), b.clone(), Some(())),
        ] {
            let x = self
                .m
                .push_local("x", alpha.clone(), None, BinderInfo::Default);
            let body = replace_term(&exp_i, &self.m.instantiate(&from), &x);
            let changed = body != exp_i;
            let motive = self.m.mk_motive(std::slice::from_ref(&x), body);
            self.m.pop_locals(1);
            if !changed {
                continue;
            }
            let want = beta(&motive, std::slice::from_ref(&to));
            let ev = self.check(e, &want)?;
            // Eq.subst {α} {motive} {a b} (h : a = b) : motive a → motive b
            let l = self.m.new_level_mvar();
            let eq_proof = match proof {
                None => hv.clone(),
                Some(()) => self.mk_app_const(
                    "Eq.symm",
                    vec![ls[0].clone()],
                    vec![alpha.clone(), a.clone(), b.clone(), hv.clone()],
                ),
            };
            let _ = l;
            let (lhs, rhs) = if proof.is_none() {
                (b.clone(), a.clone())
            } else {
                (a.clone(), b.clone())
            };
            let _ = (&lhs, &rhs);
            let t = self.mk_app_const(
                "Eq.subst",
                vec![ls[0].clone()],
                vec![
                    alpha.clone(),
                    motive,
                    to.clone(),
                    from.clone(),
                    eq_proof,
                    ev,
                ],
            );
            return Ok((t, exp));
        }
        err(
            pos,
            format!(
                "`▸`: neither side of `{}` occurs in the expected type",
                self.show(&hty)
            ),
        )
    }

    pub fn mk_app_const(&self, n: &str, ls: Vec<Level>, args: Vec<Expr>) -> Expr {
        Expr::apps(Expr::cnst(n.into(), ls), args)
    }

    fn elab_num(&mut self, n: BigNat, expected: Option<&Expr>, pos: Pos) -> EResult<(Expr, Expr)> {
        let nat = Expr::cnst("Nat".into(), vec![]);
        let Some(exp) = expected else {
            return Ok((Expr::nat(n), nat));
        };
        let w = self.whnf(exp, pos)?;
        if w == nat {
            return Ok((Expr::nat(n), exp.clone()));
        }
        // `OfNat.ofNat T n inst`, the instance found once `T` is known
        // (`Nat` by default).
        let lu = self.m.new_level_mvar();
        let tt = self.infer(exp, pos)?;
        if !self.defeq(&tt, &Expr::sort(Level::succ(lu.clone())), pos)? {
            return err(
                pos,
                format!("a numeral cannot have type `{}`", self.show(exp)),
            );
        }
        let goal = self.mk_app_const(
            "OfNat",
            vec![lu.clone()],
            vec![exp.clone(), Expr::nat(n.clone())],
        );
        let h = self.m.new_mvar(goal.clone(), MOrigin::Instance);
        self.pending_inst.push(PendingInst {
            hole: h.clone(),
            ty: goal,
            ctx: self.m.live.clone(),
            pos,
        });
        let t = self.mk_app_const("OfNat.ofNat", vec![lu], vec![exp.clone(), Expr::nat(n), h]);
        self.synthesize(false)?;
        Ok((t, exp.clone()))
    }

    fn elab_lambda(
        &mut self,
        bs: &[ast::Binder],
        body: &ast::Expr,
        expected: Option<&Expr>,
        pos: Pos,
    ) -> EResult<(Expr, Expr)> {
        let mut xs = Vec::new();
        let mut exp = expected.cloned();
        let mut result = Ok(());
        for b in bs {
            let mut dom_hint = None;
            let mut rest_hint = None;
            let mut mult_hint = None;
            if let Some(e) = &exp {
                let w = self.whnf(e, pos)?;
                if let Kind::Pi(pb, d, body) = w.kind() {
                    dom_hint = Some(d.clone());
                    rest_hint = Some(body.clone());
                    mult_hint = Some(pb.mult);
                }
            }
            let ty = match (&b.ty, &dom_hint) {
                (Some(t), _) => {
                    let t = match self.elab_type(t) {
                        Ok(t) => t,
                        Err(e) => {
                            result = Err(e);
                            break;
                        }
                    };
                    if let Some(d) = &dom_hint {
                        if let Err(e) = self.expect_type(&t, &t, d, b.pos).map_err(|_| ElabError {
                            pos: b.pos,
                            msg: format!(
                                "binder type `{}` does not match the expected `{}`",
                                self.show(&t),
                                self.show(d)
                            ),
                            auto: None,
                        }) {
                            result = Err(e);
                            break;
                        }
                    }
                    t
                }
                (None, Some(d)) => d.clone(),
                (None, None) => self.m.new_type_mvar(),
            };
            let x = self.push_scope_local(&b.name, ty, None, binder_info(b.kind));
            // A written multiplicity wins; otherwise the expected type's.
            let mult = match (mult_of(b.mult), mult_hint) {
                (lee_core::expr::Mult::Many, Some(m)) => m,
                (m, _) => m,
            };
            self.m.set_mult(&x, mult);
            exp = rest_hint.map(|r| r.instantiate1(&x));
            xs.push(x);
        }
        let n = xs.len();
        let r = result.and_then(|_| match &exp {
            Some(e) => self.check(body, e).map(|t| (t, e.clone())),
            None => self.elab(body, None),
        });
        let r = r.map(|(t, ty)| (self.m.mk_lam(&xs, t), self.m.mk_pi(&xs, ty)));
        self.pop_scope_local(n);
        r
    }

    fn elab_if(
        &mut self,
        h: Option<&String>,
        c: &ast::Expr,
        t: &ast::Expr,
        f: &ast::Expr,
        expected: Option<&Expr>,
        pos: Pos,
    ) -> EResult<(Expr, Expr)> {
        let (cv, cty) = self.elab(c, None)?;
        let w = self.whnf(&cty, c.pos)?;
        let exp = match expected {
            Some(e) => e.clone(),
            None => self.m.new_type_mvar(),
        };
        let l = merr(pos, self.m.sort_level(&exp))?;
        if w.const_name().map(|n| &**n) == Some("Bool") && h.is_none() {
            let tv = self.check(t, &exp)?;
            let fv = self.check(f, &exp)?;
            let r = self.mk_app_const("cond", vec![l], vec![exp.clone(), cv, tv, fv]);
            return Ok((r, exp));
        }
        // A proposition: `ite c t e` with `Decidable c`.
        if !merr(pos, self.m.is_prop(&cv))? {
            return err(
                c.pos,
                format!(
                    "`if` needs a `Bool` or a `Prop`, got `{}` : `{}`",
                    self.show(&cv),
                    self.show(&cty)
                ),
            );
        }
        let dec_goal = self.mk_app_const("Decidable", vec![], vec![cv.clone()]);
        self.synthesize(false)?;
        let dec = self.m.new_mvar(dec_goal.clone(), MOrigin::Instance);
        self.pending_inst.push(PendingInst {
            hole: dec.clone(),
            ty: dec_goal,
            ctx: self.m.live.clone(),
            pos: c.pos,
        });
        self.synthesize(false)?;
        match h {
            None => {
                let tv = self.check(t, &exp)?;
                let fv = self.check(f, &exp)?;
                Ok((
                    self.mk_app_const("ite", vec![l], vec![exp.clone(), cv, dec, tv, fv]),
                    exp,
                ))
            }
            Some(h) => {
                let x = self.push_scope_local(h, cv.clone(), None, BinderInfo::Default);
                let tv = self.check(t, &exp);
                let tv = tv.map(|b| self.m.mk_lam(std::slice::from_ref(&x), b));
                self.pop_scope_local(1);
                let tv = tv?;
                let not_c = self.mk_app_const("Not", vec![], vec![cv.clone()]);
                let y = self.push_scope_local(h, not_c, None, BinderInfo::Default);
                let fv = self.check(f, &exp);
                let fv = fv.map(|b| self.m.mk_lam(std::slice::from_ref(&y), b));
                self.pop_scope_local(1);
                let fv = fv?;
                Ok((
                    self.mk_app_const("dite", vec![l], vec![exp.clone(), cv, dec, tv, fv]),
                    exp,
                ))
            }
        }
    }

    fn elab_binop(
        &mut self,
        op: &str,
        a: &ast::Expr,
        b: &ast::Expr,
        expected: Option<&Expr>,
        pos: Pos,
    ) -> EResult<(Expr, Expr)> {
        let (f, swap) = match op {
            "+" => ("Add.add", false),
            "-" => ("Sub.sub", false),
            "*" => ("Mul.mul", false),
            "/" => ("Div.div", false),
            "%" => ("Mod.mod", false),
            "^" => ("Pow.pow", false),
            "++" => ("Append.append", false),
            "::" => ("List.cons", false),
            "=" => ("Eq", false),
            "≠" => ("Ne", false),
            // `a ∈ s` is `Membership.mem s a`, as in Lean.
            "∈" => ("Membership.mem", true),
            "∉" => {
                let (m, _) = self.elab_binop("∈", a, b, None, pos)?;
                let t = self.mk_app_const("Not", vec![], vec![m]);
                return Ok((t, Expr::sort(Level::Zero)));
            }
            "!=" => ("bne", false),
            "<<<" => ("ShiftLeft.shiftLeft", false),
            ">>>" => ("ShiftRight.shiftRight", false),
            "&&&" => ("AndOp.and", false),
            "|||" => ("OrOp.or", false),
            "^^^" => ("Xor.xor", false),
            "==" => ("BEq.beq", false),
            "<" => ("LT.lt", false),
            ">" => ("LT.lt", true),
            "≤" => ("LE.le", false),
            "≥" => ("LE.le", true),
            "∧" => ("And", false),
            "∨" => ("Or", false),
            "↔" => ("Iff", false),
            "&&" => ("and", false),
            "||" => ("or", false),
            "×" => ("Prod", false),
            "∘" => ("Function.comp", false),
            ">>=" => ("Monad.bind", false),
            "<$>" => ("Functor.map", false),
            "|>" => {
                // a |>.f x  =  a.f x
                let proj = |n: &str| ast::Expr {
                    pos,
                    kind: ExprKind::Proj(Box::new(a.clone()), n.to_string()),
                };
                match &b.kind {
                    ExprKind::DotIdent(n) => return self.elab(&proj(n), expected),
                    ExprKind::App(f, xs) => {
                        if let ExprKind::DotIdent(n) = &f.kind {
                            let app = ast::Expr {
                                pos,
                                kind: ExprKind::App(Box::new(proj(n)), xs.clone()),
                            };
                            return self.elab(&app, expected);
                        }
                    }
                    _ => {}
                }
                // a |> f  =  f a
                let app = ast::Expr {
                    pos,
                    kind: ExprKind::App(Box::new(b.clone()), vec![Arg::Pos(a.clone())]),
                };
                return self.elab(&app, expected);
            }
            "<|" => {
                let app = ast::Expr {
                    pos,
                    kind: ExprKind::App(Box::new(a.clone()), vec![Arg::Pos(b.clone())]),
                };
                return self.elab(&app, expected);
            }
            _ => return err(pos, format!("unknown operator `{op}`")),
        };
        let (x, y) = if swap { (b, a) } else { (a, b) };
        // Elaborate a side that is not a numeral first, so that its type
        // decides the numeral's. Operators mean the root names, whatever
        // the namespace (`Bits.and` does not capture `&&`).
        let f = format!("_root_.{f}");
        self.elab_named_app(&f, vec![AArg::Syn(x), AArg::Syn(y)], expected, pos)
    }

    pub fn elab_named_app(
        &mut self,
        f: &str,
        args: Vec<AArg>,
        expected: Option<&Expr>,
        pos: Pos,
    ) -> EResult<(Expr, Expr)> {
        let head = ast::Expr {
            pos,
            kind: ExprKind::Ident(f.into(), None),
        };
        self.elab_app(&head, args, vec![], expected)
    }

    // ---- names ----------------------------------------------------------------

    /// The hypothesis `n` when it is a local of the context: after `cases`
    /// or `subst` a name may stand for a term instead (`b` for `a + 1`),
    /// which cannot be rewritten, cleared or changed in place.
    pub fn lookup_hyp(&self, n: &str) -> Option<Expr> {
        self.lookup_local(n)
            .filter(|x| matches!(x.kind(), Kind::FVar(_)))
    }

    pub fn lookup_local(&self, n: &str) -> Option<Expr> {
        self.scope
            .iter()
            .rev()
            .find(|(m, _)| m == n)
            .map(|(_, e)| e.clone())
    }

    fn is_rec_name(&self, n: &str) -> bool {
        match &self.rec {
            Some(r) => n == r.short || n == &*r.full || Some(n) == r.full.rsplit('.').next(),
            None => false,
        }
    }

    pub fn const_term(
        &mut self,
        n: &Name,
        ls: Option<&Vec<ast::Level>>,
        pos: Pos,
    ) -> EResult<(Expr, Expr)> {
        let d = self.st.env.get(n).unwrap();
        let k = d.lparams.len();
        let levels = match ls {
            Some(ls) => {
                if ls.len() != k {
                    return err(pos, format!("`{n}` takes {k} universe arguments"));
                }
                let mut out = Vec::new();
                for l in ls {
                    out.push(self.elab_level(l, pos)?);
                }
                out
            }
            None => (0..k).map(|_| self.m.new_level_mvar()).collect(),
        };
        let t = Expr::cnst(n.clone(), levels.clone());
        let ty = merr(pos, self.m.const_type(n, &levels))?;
        Ok((t, ty))
    }

    /// Resolves the head of an application: (term, type, self argument for
    /// field notation, is a recursive call).
    fn resolve_head(
        &mut self,
        e: &ast::Expr,
        expected: Option<&Expr>,
    ) -> EResult<(Expr, Expr, Recv, bool)> {
        let pos = e.pos;
        match &e.kind {
            ExprKind::Ident(n, ls) | ExprKind::Explicit(n, ls) => {
                if ls.is_none() {
                    if let Some(x) = self.lookup_local(n) {
                        let ty = self.infer(&x, pos)?;
                        return Ok((x, ty, None, false));
                    }
                    if self.is_rec_name(n) {
                        self.st.rec_used.set(true);
                        let r = self.rec.as_ref().unwrap();
                        let x = Expr::fvar(r.frec);
                        let ty = self.infer(&x, pos)?;
                        return Ok((x, ty, None, true));
                    }
                }
                if self.st.resolve_global(n).is_none() {
                    if let Some(f) = self.st.failed_decl(n) {
                        return err(
                            pos,
                            format!("`{f}` did not check (its declaration failed above)"),
                        );
                    }
                }
                if let Some(g) = self.st.resolve_global(n) {
                    let (t, ty) = self.const_term(&g, ls.as_ref(), pos)?;
                    return Ok((t, ty, None, false));
                }
                // `x.f.g` with `x` a local or a constant.
                let parts: Vec<&str> = n.split('.').collect();
                for k in (1..parts.len()).rev() {
                    let prefix = parts[..k].join(".");
                    let base = if let Some(x) = self.lookup_local(&prefix) {
                        Some(x)
                    } else if self.is_rec_name(&prefix) {
                        None
                    } else {
                        self.st.resolve_global(&prefix).map(|g| {
                            let d = self.st.env.get(&g).unwrap();
                            let k = d.lparams.len();
                            let ls: Vec<Level> = (0..k).map(|_| self.m.new_level_mvar()).collect();
                            Expr::cnst(g, ls)
                        })
                    };
                    if let Some(base) = base {
                        let mut cur = base;
                        let mut cur_ty = self.infer(&cur, pos)?;
                        // Apply implicit arguments of a constant base.
                        if matches!(cur.kind(), Kind::Const(..)) {
                            let (c, cty) = self.apply_implicits(cur, cur_ty, pos)?;
                            cur = c;
                            cur_ty = cty;
                        }
                        let fields = &parts[k..];
                        for f in &fields[..fields.len() - 1] {
                            let (t, ty) = self.project(cur, cur_ty, f, pos)?;
                            cur = t;
                            cur_ty = ty;
                        }
                        let (fun, fty, selfarg) =
                            self.method(cur, cur_ty, fields[fields.len() - 1], pos)?;
                        let is_rec = self
                            .rec
                            .as_ref()
                            .map(|r| matches!(fun.kind(), Kind::FVar(id) if *id == r.frec))
                            .unwrap_or(false);
                        return Ok((fun, fty, selfarg, is_rec));
                    }
                }
                if self.auto_bound && is_auto_bound_name(n) {
                    return Err(ElabError {
                        pos,
                        msg: format!("unknown identifier `{n}`"),
                        auto: Some(n.clone()),
                    });
                }
                err(
                    pos,
                    format!("unknown identifier `{n}`{}", self.did_you_mean(n)),
                )
            }
            ExprKind::DotIdent(c) => {
                let Some(exp) = expected else {
                    return err(pos, format!("`.{c}` needs a known expected type"));
                };
                let mut w = self.whnf(exp, pos)?;
                // Strip a function type: `.succ` against `Nat → Nat`.
                while let Kind::Pi(_, d, b) = w.kind() {
                    let x = self.m.push_local("x", d.clone(), None, BinderInfo::Default);
                    let b2 = b.instantiate1(&x);
                    self.m.pop_locals(1);
                    w = self.whnf(&b2, pos)?;
                }
                let Some(tn) = w.head().const_name().cloned() else {
                    return err(
                        pos,
                        format!(
                            "`.{c}`: the expected type `{}` is not known",
                            self.show(exp)
                        ),
                    );
                };
                let full = format!("{tn}.{c}");
                if self.st.env.get(&full).is_none() {
                    return err(pos, format!("unknown constant `{full}`"));
                }
                let (t, ty) = self.const_term(&full.as_str().into(), None, pos)?;
                Ok((t, ty, None, false))
            }
            ExprKind::Proj(base, f) => {
                let (b, bty) = self.elab(base, None)?;
                let (fun, fty, selfarg) = self.method(b, bty, f, pos)?;
                let is_rec = self
                    .rec
                    .as_ref()
                    .map(|r| matches!(fun.kind(), Kind::FVar(id) if *id == r.frec))
                    .unwrap_or(false);
                Ok((fun, fty, selfarg, is_rec))
            }
            _ => {
                let (t, ty) = self.elab(e, None)?;
                Ok((t, ty, None, false))
            }
        }
    }

    fn apply_implicits(&mut self, mut t: Expr, mut ty: Expr, _pos: Pos) -> EResult<(Expr, Expr)> {
        while let Kind::Pi(b, d, body) = ty.kind() {
            if b.info == BinderInfo::Default {
                break;
            }
            let mv = if b.info == BinderInfo::Instance {
                let h = self.m.new_mvar(d.clone(), MOrigin::Instance);
                self.pending_inst.push(PendingInst {
                    hole: h.clone(),
                    ty: d.clone(),
                    ctx: self.m.live.clone(),
                    pos: _pos,
                });
                h
            } else {
                self.m.new_mvar(d.clone(), MOrigin::Natural)
            };
            let body = body.instantiate1(&mv);
            t = Expr::app(t, mv);
            ty = body;
        }
        Ok((t, ty))
    }

    /// The structure name of a type, after unfolding.
    fn type_head(&mut self, ty: &Expr, pos: Pos) -> EResult<Option<Name>> {
        let t = self.m.instantiate(ty);
        if let Some(n) = t.head().const_name() {
            return Ok(Some(n.clone()));
        }
        let w = self.whnf(&t, pos)?;
        Ok(w.head().const_name().cloned())
    }

    /// `e.f` as a value: a structure field or `T.f e`.
    pub fn project(&mut self, e: Expr, ety: Expr, f: &str, pos: Pos) -> EResult<(Expr, Expr)> {
        let (fun, fty, selfarg) = self.method(e, ety, f, pos)?;
        self.apply_args(fun, fty, VecDeque::new(), vec![], selfarg, None, false, pos)
    }

    /// Field notation: returns the function and the argument to insert.
    fn method(&mut self, e: Expr, ety: Expr, f: &str, pos: Pos) -> EResult<(Expr, Expr, Recv)> {
        let mut ty = self.m.instantiate(&ety);
        loop {
            let head = ty.head().const_name().cloned();
            if let Some(s) = &head {
                // Numeric field: the i-th field of a structure.
                if let Ok(i) = f.parse::<usize>() {
                    if let Some(info) = self.st.structs.get(s) {
                        if i == 0 || i > info.fields.len() {
                            return err(pos, format!("`{s}` has {} fields", info.fields.len()));
                        }
                        let pn: Name = format!("{s}.{}", info.fields[i - 1]).into();
                        let (t, fty) = self.const_term(&pn, None, pos)?;
                        return Ok((t, fty, Some((e, s.clone()))));
                    }
                }
                let full = format!("{s}.{f}");
                if let Some(r) = &self.rec {
                    if *r.full == *full {
                        self.st.rec_used.set(true);
                        let x = Expr::fvar(r.frec);
                        let fty = self.infer(&x, pos)?;
                        return Ok((x, fty, Some((e, s.clone()))));
                    }
                }
                if self.st.env.get(&full).is_some() {
                    let (t, fty) = self.const_term(&full.as_str().into(), None, pos)?;
                    return Ok((t, fty, Some((e, s.clone()))));
                }
            }
            // Unfold the type one step and retry.
            let mut w = self.whnf(&ty, pos)?;
            if is_flex(&w) {
                // Unknown so far: solve what is pending, approximating if stuck.
                self.synthesize(false)?;
                self.m.approx = true;
                let r = self.m.process_postponed();
                self.m.approx = false;
                merr(pos, r)?.ok();
                let t = self.m.instantiate(&ty);
                w = self.whnf(&t, pos)?;
            }
            if w == ty {
                let tyname = head
                    .map(|h| h.to_string())
                    .unwrap_or_else(|| self.show(&ty));
                let mut nss = vec![tyname.clone()];
                if let Some(c) = e.head().const_name() {
                    nss.push(c.to_string());
                }
                return err(
                    pos,
                    format!(
                        "no field or function `{f}` for `{}` of type `{tyname}`{}",
                        self.show(&e),
                        self.did_you_mean_in(&nss, f)
                    ),
                );
            }
            if let Kind::Pi(..) = w.kind() {
                let full = format!("Function.{f}");
                if self.st.env.get(&full).is_some() {
                    let (t, fty) = self.const_term(&full.as_str().into(), None, pos)?;
                    return Ok((t, fty, Some((e, "→".into()))));
                }
            }
            if w.head().const_name() == ty.head().const_name() && w.head().const_name().is_some() {
                let tyname = self.show(&ty);
                let nss: Vec<String> = ty
                    .head()
                    .const_name()
                    .map(|c| c.to_string())
                    .into_iter()
                    .collect();
                return err(
                    pos,
                    format!(
                        "no field or function `{f}` for type `{tyname}`{}",
                        self.did_you_mean_in(&nss, f)
                    ),
                );
            }
            ty = w;
        }
    }

    // ---- application -------------------------------------------------------------

    pub fn elab_app(
        &mut self,
        head: &ast::Expr,
        args: Vec<AArg>,
        named: Vec<(String, AArg)>,
        expected: Option<&Expr>,
    ) -> EResult<(Expr, Expr)> {
        let pos = head.pos;
        // A name that `open` brings in from several namespaces: the one
        // with which the application elaborates, as in Lean; an error if
        // none or more than one does.
        if let ExprKind::Ident(n, ls) = &head.kind {
            if self.lookup_local(n).is_none() && !self.is_rec_name(n) {
                let amb = self.st.ambiguous_open(n);
                if !amb.is_empty() {
                    let mut ok: Vec<String> = Vec::new();
                    for c in &amb {
                        let h2 = ast::Expr {
                            pos,
                            kind: ExprKind::Ident(c.clone(), ls.clone()),
                        };
                        let mk = self.m.mark();
                        let (pi, pb) = (self.pending_inst.len(), self.pending_by.len());
                        let r = self.elab_app(&h2, args.clone(), named.clone(), expected);
                        // Its type must fit the expected one too.
                        let r = match (r, expected) {
                            (Ok((_, ty)), Some(e)) => match self.defeq(&ty, e, pos) {
                                Ok(true) => Ok(()),
                                _ => Err(()),
                            },
                            (Ok(_), None) => Ok(()),
                            (Err(_), _) => Err(()),
                        };
                        self.m.rollback(mk);
                        self.pending_inst.truncate(pi);
                        self.pending_by.truncate(pb);
                        if r.is_ok() {
                            ok.push(c.clone());
                        }
                    }
                    if ok.len() == 1 {
                        let h2 = ast::Expr {
                            pos,
                            kind: ExprKind::Ident(ok[0].clone(), ls.clone()),
                        };
                        return self.elab_app(&h2, args, named, expected);
                    }
                    // Several fit: an error, as in Lean. None fits: the one
                    // opened last, as before v2.9 (its error is the one to
                    // show; an inner name may be the ambiguous one).
                    if ok.len() > 1 {
                        return err(
                            pos,
                            format!(
                                "ambiguous name `{n}`: it could be {}; write the full name",
                                ok.iter()
                                    .map(|c| format!("`{c}`"))
                                    .collect::<Vec<_>>()
                                    .join(" or ")
                            ),
                        );
                    }
                }
            }
        }
        let explicit = matches!(head.kind, ExprKind::Explicit(..));
        let (f, fty, selfarg, is_rec) = self.resolve_head(head, expected)?;
        let mut fixed = match (&self.rec, is_rec && selfarg.is_none() && !explicit) {
            (Some(r), true) => r.fixed_vars.clone(),
            _ => Vec::new(),
        };
        // A `def` with `variable` parameters, called inside its own
        // equations (`simp [f]`): those parameters as in scope.
        if fixed.is_empty() && !is_rec && selfarg.is_none() && !explicit {
            let c = f.const_name().filter(|c| self.eq_defs.contains(*c));
            if let Some(vs) = c.and_then(|c| self.st.def_vars.get(c)).cloned() {
                let xs: Vec<Expr> = vs.iter().filter_map(|v| self.lookup_local(v)).collect();
                if xs.len() == vs.len() && !vs.iter().any(|v| v.starts_with('_')) {
                    fixed = xs;
                }
            }
        }
        if !fixed.is_empty() {
            // As Lean: the section variables fixed; else written out.
            let mk = self.m.mark();
            let f2 = Expr::apps(f.clone(), fixed);
            let r = self.infer(&f2, pos).and_then(|fty2| {
                self.apply_args(
                    f2,
                    fty2,
                    args.clone().into(),
                    named.clone(),
                    None,
                    expected,
                    explicit,
                    pos,
                )
            });
            match r {
                Ok((t, ty)) => {
                    if is_rec {
                        let t2 = self.rec_call(&t, pos)?;
                        return Ok((t2, ty));
                    }
                    return Ok((t, ty));
                }
                Err(_) => self.m.rollback(mk),
            }
        }
        let (t, ty) =
            self.apply_args(f, fty, args.into(), named, selfarg, expected, explicit, pos)?;
        if is_rec {
            let t2 = self.rec_call(&t, pos)?;
            return Ok((t2, ty));
        }
        Ok((t, ty))
    }

    /// Unifies the type of `f a₁ … aₙ` (`fty` the type of `f`, `n`
    /// explicit arguments) with `expected` when it does not depend on
    /// the arguments and no implicit argument comes between them.
    fn propagate_expected(
        &mut self,
        fty: &Expr,
        n: usize,
        expected: &Expr,
        pos: Pos,
    ) -> EResult<()> {
        // Later binder types may mention the arguments (`h : p w`); the
        // result type may not.
        let mut t = fty.clone();
        let mut xs = Vec::new();
        for _ in 0..n {
            let Kind::Pi(b, d, body) = t.kind() else {
                break;
            };
            if b.info != BinderInfo::Default {
                break;
            }
            let x = self.m.push_local("x✝", d.clone(), None, b.info);
            t = body.instantiate1(&x);
            xs.push(x);
        }
        let k = xs.len();
        let dependent = xs.iter().any(|x| t.mentions_fvar(Meta::fvar_id(x)));
        self.m.pop_locals(k);
        if k < n || dependent {
            return Ok(());
        }
        if matches!(t.kind(), Kind::Pi(b, _, _) if b.info != BinderInfo::Default) {
            return Ok(());
        }
        if self.m.first_unassigned(&t).is_none() && self.m.first_unassigned(expected).is_none() {
            return Ok(());
        }
        let mk = self.m.mark();
        let saved = std::mem::replace(&mut self.m.approx, true);
        let r = self.defeq(&t, expected, pos);
        self.m.approx = saved;
        if !r? {
            self.m.rollback(mk);
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub fn apply_args(
        &mut self,
        mut f: Expr,
        mut fty: Expr,
        mut args: VecDeque<AArg>,
        mut named: Vec<(String, AArg)>,
        mut selfarg: Option<(Expr, Name)>,
        expected: Option<&Expr>,
        explicit: bool,
        pos: Pos,
    ) -> EResult<(Expr, Expr)> {
        let mut postponed: Vec<(Expr, &ast::Expr, Expr)> = Vec::new();
        let mut propagated = false;
        // A function with `requires`: its preconditions, proved here.
        let auto: Vec<String> = match f.kind() {
            Kind::Const(n, _) => self.st.auto_params.get(n).cloned(),
            Kind::FVar(id) => self
                .rec
                .as_ref()
                .filter(|r| r.frec == *id)
                .and_then(|r| self.st.auto_params.get(&r.full).cloned()),
            _ => None,
        }
        .unwrap_or_default();
        loop {
            if !matches!(fty.kind(), Kind::Pi(..)) {
                if args.is_empty() && named.is_empty() && selfarg.is_none() {
                    break;
                }
                fty = self.whnf(&fty, pos)?;
                if !matches!(fty.kind(), Kind::Pi(..)) {
                    if is_flex(&fty) {
                        // An unknown function type: make it `?A → ?B`.
                        let a = self.m.new_type_mvar();
                        let x = self.m.push_local("x", a.clone(), None, BinderInfo::Default);
                        let b = self.m.new_type_mvar();
                        let pi = self.m.mk_pi(std::slice::from_ref(&x), b);
                        self.m.pop_locals(1);
                        if self.defeq(&fty, &pi, pos)? {
                            fty = pi;
                            continue;
                        }
                    }
                    if selfarg.is_some() && args.is_empty() && named.is_empty() {
                        return err(
                            pos,
                            format!(
                                "field notation: `{}` has no argument of the right type",
                                self.show(&f)
                            ),
                        );
                    }
                    return err(
                        pos,
                        format!(
                            "function expected: `{}` has type `{}`, too many arguments",
                            self.show(&f),
                            self.show(&fty)
                        ),
                    );
                }
            }
            let Kind::Pi(b, dom, body) = fty.kind() else {
                unreachable!()
            };
            let (b, dom, body) = (b.clone(), dom.clone(), body.clone());
            let val = if let Some(i) = named.iter().position(|(n, _)| **n == *b.name) {
                let (_, a) = named.remove(i);
                self.elab_arg(a, &dom, &mut postponed)?
            } else if !explicit && b.info == BinderInfo::Implicit {
                if args.is_empty()
                    && named.is_empty()
                    && selfarg.is_none()
                    && self.stop_trailing(&dom, expected)
                {
                    break;
                }
                self.m.new_mvar(dom.clone(), MOrigin::Natural)
            } else if b.info == BinderInfo::Instance
                && (!explicit
                    || matches!(args.front(), Some(AArg::Syn(a)) if matches!(a.kind, ast::ExprKind::Hole)))
            {
                // `@f _` at an instance argument: the instance search fills it.
                if explicit {
                    args.pop_front();
                }
                let h = self.m.new_mvar(dom.clone(), MOrigin::Instance);
                self.pending_inst.push(PendingInst {
                    hole: h.clone(),
                    ty: dom.clone(),
                    ctx: self.m.live.clone(),
                    pos,
                });
                h
            } else {
                let mut used_self = false;
                let mut v = None;
                // As in Lean, the receiver goes to the first explicit
                // argument whose declared type has the right head: a domain
                // that was a type variable (now a metavariable, possibly
                // solved by earlier arguments) does not count.
                let declared_var = matches!(dom.head().kind(), Kind::MVar(..));
                if let Some((se, sname)) = selfarg.as_ref().filter(|_| !declared_var) {
                    let th = if &**sname == "→" {
                        let w = self.whnf(&dom, pos)?;
                        matches!(w.kind(), Kind::Pi(..)).then(|| sname.clone())
                    } else {
                        self.type_head(&dom, pos)?
                    };
                    if th.as_ref() == Some(sname) {
                        let sty = self.infer(se, pos)?;
                        self.expect_type(se, &sty, &dom, pos)?;
                        v = Some(se.clone());
                        used_self = true;
                    }
                }
                if !used_self && !propagated && named.is_empty() && selfarg.is_none() {
                    // Learn from the expected type before the arguments,
                    // when the result does not depend on them.
                    propagated = true;
                    if let Some(exp) = expected {
                        self.propagate_expected(&fty, args.len(), exp, pos)?;
                    }
                }
                if used_self {
                    selfarg = None;
                    v.unwrap()
                } else if let Some(a) = args.pop_front() {
                    self.elab_arg(a, &dom, &mut postponed)?
                } else if !explicit && auto.iter().any(|n| **n == *b.name) {
                    self.prove_requires(&f, &b.name, &dom, pos)?
                } else if !named.is_empty() || selfarg.is_some() {
                    return err(
                        pos,
                        format!(
                            "missing explicit argument `{}` before the named or field arguments",
                            b.name
                        ),
                    );
                } else {
                    break;
                }
            };
            f = Expr::app(f, val.clone());
            fty = body.instantiate1(&val);
            // As Lean's `instantiate`: a λ put at the head of an
            // application is applied (`div := fun a b => …` makes the next
            // field's type `a / a`, not `(fun a b => …) a a`).
            if matches!(val.kind(), Kind::Lam(..)) {
                fty = beta_lams(&fty);
            }
        }
        if !named.is_empty() {
            return err(pos, format!("no argument named `{}`", named[0].0));
        }
        let mut exp_failed = false;
        if let Some(exp) = expected {
            let mk = self.m.mark();
            if !self.defeq(&fty, exp, pos)? {
                self.m.rollback(mk);
                exp_failed = true;
            }
        }
        for (hole, s, dom) in postponed {
            let dom = self.m.instantiate(&dom);
            let v = self.check(s, &dom)?;
            if !self.defeq(&hole, &v, s.pos)? {
                // The application's type did not fit the expected one, and
                // a postponed argument then clashed with what that attempt
                // left: report the application's mismatch.
                if let (true, Some(exp)) = (exp_failed, expected) {
                    let (f, fty) = (self.m.instantiate(&f), self.m.instantiate(&fty));
                    self.expect_type(&f, &fty, exp, pos)?;
                }
                // The expected type fixed this argument (`List.Perm.swap 1 2`
                // where the type needs `swap 2 1`).
                let (want, got) = (self.m.instantiate(&hole), self.m.instantiate(&v));
                let exp = expected.map(|e| self.show(e)).unwrap_or_default();
                return err(
                    s.pos,
                    format!(
                        "type mismatch: this argument is\n  {}\nbut the expected type\n  {exp}\nneeds it to be\n  {}",
                        self.show(&got),
                        self.show(&want)
                    ),
                );
            }
        }
        self.synthesize(false)?;
        Ok((f, fty))
    }

    /// The precondition `name : dom` of a call of `f` (a function with
    /// `requires`), proved from the context by `assumption`, `decide` or
    /// `omega`.
    fn prove_requires(&mut self, f: &Expr, name: &str, dom: &Expr, pos: Pos) -> EResult<Expr> {
        let tacs = {
            let src = "example : True := by\n  first | assumption | decide | omega\n";
            let d = lee_syntax::parse_file(src).expect("the precondition tactic parses");
            match &d[0] {
                ast::Decl::Def {
                    body: ast::DefBody::Expr(e),
                    ..
                } => match &e.kind {
                    ExprKind::By(t) => t.clone(),
                    _ => unreachable!(),
                },
                _ => unreachable!(),
            }
        };
        match self.elab_by(&tacs, Some(dom), pos) {
            Ok((v, _)) => Ok(v),
            Err(_) => {
                let dom = self.m.instantiate(dom);
                err(
                    pos,
                    format!(
                        "cannot prove the precondition `{name} : {}` of `{}`: give it as an argument, or put it in the context (`if {name} : … then … else …`, `have`)",
                        self.show(&dom),
                        self.show(f.head())
                    ),
                )
            }
        }
    }

    /// Do not insert trailing implicit arguments when the expected type is
    /// itself a function with an implicit binder.
    fn stop_trailing(&mut self, _dom: &Expr, expected: Option<&Expr>) -> bool {
        if let Some(e) = expected {
            let e = self.m.instantiate(e);
            if let Kind::Pi(b, ..) = e.kind() {
                return b.info != BinderInfo::Default;
            }
        }
        false
    }

    fn elab_arg<'s>(
        &mut self,
        a: AArg<'s>,
        dom: &Expr,
        postponed: &mut Vec<(Expr, &'s ast::Expr, Expr)>,
    ) -> EResult<Expr> {
        match a {
            AArg::Done(t, ty) => {
                self.expect_type(&t, &ty, dom, self.decl_pos)?;
                Ok(t)
            }
            AArg::Syn(s) => {
                let d = self.m.instantiate(dom);
                // An argument that will get implicit lambdas needs its type known.
                let implicit_dom =
                    matches!(d.kind(), Kind::Pi(b, _, _) if b.info != BinderInfo::Default);
                let holes = self.m.first_unassigned(&d).is_some();
                if (postponable(s) || implicit_dom) && holes {
                    let h = self.m.new_mvar(d.clone(), MOrigin::Natural);
                    postponed.push((h.clone(), s, d));
                    return Ok(h);
                }
                if !holes {
                    return self.check(s, &d);
                }
                // Its type waits on holes that later arguments or the
                // expected type fill (a structure instance's parent fields:
                // `zero_ne_one := t` before `toZero` is built): if it does
                // not fit yet, try it again after them.
                let mk = self.m.mark();
                let pb = self.pending_by.len();
                // The instances that attempt asked for go with it (leemath
                // #35: `zero_ne_one := t` left `[C ?α]` behind, `?α` undone).
                let pi = self.pending_inst.len();
                match self.check(s, &d) {
                    Ok(v) => Ok(v),
                    Err(_) => {
                        self.m.rollback(mk);
                        self.pending_by.truncate(pb);
                        self.pending_inst.truncate(pi);
                        let h = self.m.new_mvar(d.clone(), MOrigin::Natural);
                        postponed.push((h.clone(), s, d));
                        Ok(h)
                    }
                }
            }
        }
    }

    // ---- recursive calls --------------------------------------------------------------

    fn rec_call(&mut self, t: &Expr, pos: Pos) -> EResult<Expr> {
        let r = self.rec.clone().unwrap();
        let (_, args) = t.unfold_apps();
        if self.runtime {
            // The local becomes the constant once the pass is over.
            return Ok(t.clone());
        }
        if let Some(w) = &r.wf {
            return self.wf_call(w, &args, pos);
        }
        let Some(sr) = &r.kernel else {
            return err(
                pos,
                format!(
                    "`{}` calls itself: recursion needs structural recursion or `partial def`",
                    r.full
                ),
            );
        };
        if args.len() <= sr.rec_pos {
            return err(
                pos,
                format!(
                    "structural recursion: `{}` must be applied to its recursion argument here",
                    r.short
                ),
            );
        }
        for (i, x) in &sr.fixed {
            if !self.defeq(&args[*i], x, pos)? {
                self.st.vary_hint.set(Some(*i));
                return err(
                    pos,
                    format!(
                        "structural recursion: argument #{} of `{}` changes in this call (`{}` instead of `{}`)",
                        i + 1,
                        r.short,
                        self.show(&args[*i]),
                        self.show(x)
                    ),
                );
            }
        }
        let mut want: Vec<Expr> = sr.idx_pos.iter().map(|i| args[*i].clone()).collect();
        want.push(args[sr.rec_pos].clone());
        let mut rest: Vec<Expr> = sr.vary.iter().map(|i| args[*i].clone()).collect();
        rest.extend(args[sr.rec_pos + 1..].iter().cloned());
        // Search the `below` locals, innermost first.
        let belows: Vec<u64> = self
            .m
            .live
            .iter()
            .rev()
            .copied()
            .filter(|id| &*self.m.locals[id].name == "_below")
            .collect();
        self.m.opaque.insert(sr.motive);
        let mut found = None;
        for b in belows {
            let ty = self.m.locals[&b].ty.clone();
            if let Some(v) = self.find_below(Expr::fvar(b), ty, &want, sr.motive, pos, 0)? {
                found = Some(v);
                break;
            }
        }
        self.m.opaque.remove(&sr.motive);
        match found {
            Some(v) => Ok(Expr::apps(v, rest)),
            None => err(
                pos,
                format!(
                    "structural recursion: `{}` is not a structural subterm of the recursion argument (argument #{} of `{}`)",
                    self.show(&args[sr.rec_pos]),
                    sr.rec_pos + 1,
                    r.short
                ),
            ),
        }
    }

    fn find_below(
        &mut self,
        t: Expr,
        ty: Expr,
        want: &[Expr],
        motive: u64,
        pos: Pos,
        depth: usize,
    ) -> EResult<Option<Expr>> {
        if depth > 64 {
            return Ok(None);
        }
        let w = self.whnf(&ty, pos)?;
        let (h, args) = w.unfold_apps();
        let Kind::Const(n, ls) = h.kind() else {
            return Ok(None);
        };
        if &**n != "PProd" || args.len() != 2 {
            return Ok(None);
        }
        let (a, b) = (args[0].clone(), args[1].clone());
        let fst = self.mk_app_const(
            "PProd.fst",
            ls.to_vec(),
            vec![a.clone(), b.clone(), t.clone()],
        );
        let snd = self.mk_app_const("PProd.snd", ls.to_vec(), vec![a.clone(), b.clone(), t]);
        let aw = self.whnf(&a, pos)?;
        let (ah, aargs) = aw.unfold_apps();
        if matches!(ah.kind(), Kind::FVar(id) if *id == motive) {
            if aargs.len() == want.len() {
                let mk = self.m.mark();
                let mut ok = true;
                for (x, y) in aargs.iter().zip(want) {
                    if !self.defeq(x, y, pos)? {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    return Ok(Some(fst));
                }
                self.m.rollback(mk);
            }
        } else if let Some(r) = self.find_below(fst, a, want, motive, pos, depth + 1)? {
            return Ok(Some(r));
        }
        self.find_below(snd, b, want, motive, pos, depth + 1)
    }

    // ---- anonymous constructors and structure instances ----------------------------

    fn expected_inductive(
        &mut self,
        expected: Option<&Expr>,
        pos: Pos,
        what: &str,
    ) -> EResult<(Name, Expr)> {
        let Some(exp) = expected else {
            return err(pos, format!("{what} needs a known expected type"));
        };
        let w = self.whnf(exp, pos)?;
        let Some(n) = w.head().const_name().cloned() else {
            return err(
                pos,
                format!(
                    "{what}: the expected type `{}` is not known",
                    self.show(exp)
                ),
            );
        };
        Ok((n, w))
    }

    fn elab_anon(
        &mut self,
        items: &[ast::Expr],
        expected: Option<&Expr>,
        pos: Pos,
    ) -> EResult<(Expr, Expr)> {
        let (n, w) = self.expected_inductive(expected, pos, "`⟨...⟩`")?;
        let Some(DeclKind::Inductive { ctors, .. }) = self.st.env.get(&n).map(|d| &d.kind) else {
            return err(pos, format!("`⟨...⟩`: `{n}` is not an inductive type"));
        };
        if ctors.len() != 1 {
            return err(
                pos,
                format!("`⟨...⟩`: `{n}` must have exactly one constructor"),
            );
        }
        let c = ctors[0].clone();
        let (ct, cty) = self.const_term(&c, None, pos)?;
        // Count explicit fields to nest extra items into the last one.
        let mut nexplicit = 0;
        let mut t = cty.clone();
        while let Kind::Pi(b, _, body) = t.kind() {
            if b.info == BinderInfo::Default {
                nexplicit += 1;
            }
            t = body.clone();
        }
        let items: Vec<ast::Expr> = if items.len() > nexplicit && nexplicit > 0 {
            let mut v: Vec<ast::Expr> = items[..nexplicit - 1].to_vec();
            v.push(ast::Expr {
                pos,
                kind: ExprKind::Anon(items[nexplicit - 1..].to_vec()),
            });
            v
        } else {
            items.to_vec()
        };
        if items.len() != nexplicit {
            return err(
                pos,
                format!(
                    "`⟨...⟩`: `{c}` takes {nexplicit} explicit arguments, given {}",
                    items.len()
                ),
            );
        }
        let args: VecDeque<AArg> = items.iter().map(AArg::Syn).collect();
        let _ = w;
        self.apply_args(ct, cty, args, vec![], None, expected, false, pos)
    }

    fn elab_struct_inst(
        &mut self,
        base: Option<&ast::Expr>,
        fields: &[(String, ast::Expr)],
        ty: Option<&ast::Expr>,
        expected: Option<&Expr>,
        pos: Pos,
    ) -> EResult<(Expr, Expr)> {
        let mut exp = match ty {
            Some(t) => Some(self.elab_type(t)?),
            None => expected.cloned(),
        };
        // `{ s with … }` has the type of `s` when nothing else says.
        let mut base_pre = None;
        if let Some(b) = base {
            let known = match &exp {
                Some(e) => {
                    let w = self.whnf(e, pos)?;
                    w.head().const_name().is_some()
                }
                None => false,
            };
            if !known {
                let (v, t) = self.elab(b, None)?;
                if let Some(e) = &exp {
                    self.expect_type(&v, &t, e, pos)?;
                }
                exp = Some(t);
                base_pre = Some(v);
            }
        }
        let (n, _) = self.expected_inductive(exp.as_ref(), pos, "a structure instance")?;
        let Some(info) = self.st.structs.get(&n).cloned() else {
            return err(pos, format!("`{n}` is not a structure"));
        };
        let flat = self.st.flat_fields(&n);
        for (f, _) in fields {
            if !info.fields.iter().any(|g| **g == **f) && !flat.iter().any(|g| **g == **f) {
                return err(pos, format!("`{n}` has no field `{f}`"));
            }
        }
        // `extends`: a parent not given whole is built from the inherited
        // fields given (and the base's parent, and the parent's defaults).
        let mut parent_insts: Vec<(Name, ast::Expr)> = Vec::new();
        for (pf, p) in &info.parents {
            if fields.iter().any(|(g, _)| **g == **pf) {
                continue;
            }
            let pflat = self.st.flat_fields(p);
            let sub: Vec<(String, ast::Expr)> = fields
                .iter()
                .filter(|(g, _)| pflat.iter().any(|h| **h == **g))
                .cloned()
                .collect();
            if base.is_some() && sub.is_empty() {
                continue;
            }
            let pbase = base.map(|b| {
                Box::new(ast::Expr {
                    pos: b.pos,
                    kind: ast::ExprKind::Proj(Box::new(b.clone()), pf.to_string()),
                })
            });
            parent_insts.push((
                pf.clone(),
                ast::Expr {
                    pos,
                    kind: ast::ExprKind::StructInst(pbase, sub, None),
                },
            ));
        }
        let base_v = match (base_pre, base) {
            (Some(v), _) => Some(v),
            (None, Some(b)) => Some(self.check(b, exp.as_ref().unwrap())?),
            (None, None) => None,
        };
        let (ct, cty) = self.const_term(&info.ctor, None, pos)?;
        let mut args: VecDeque<AArg> = VecDeque::new();
        let mut defaults: Vec<ast::Expr> = Vec::new();
        // Build the argument list in field order.
        let mut named: Vec<(String, AArg)> = Vec::new();
        for f in &info.fields {
            if let Some((_, v)) = fields.iter().find(|(g, _)| **g == **f) {
                named.push((f.to_string(), AArg::Syn(v)));
            } else if let Some((_, v)) = parent_insts.iter().find(|(g, _)| g == f) {
                named.push((f.to_string(), AArg::Syn(v)));
            } else if let Some(b) = &base_v {
                let proj: Name = format!("{n}.{f}").into();
                let bty = self.infer(b, pos)?;
                let (pt, pty) = self.project(b.clone(), bty, f, pos)?;
                let _ = proj;
                named.push((f.to_string(), AArg::Done(pt, pty)));
            } else if let Some(d) = info.defaults.get(&**f) {
                defaults.push(d.clone());
            } else {
                return err(pos, format!("missing field `{f}` in a `{n}` instance"));
            }
        }
        // Defaults go by name too (they were cloned above to live long enough).
        let mut di = 0;
        let mut named2: Vec<(String, AArg)> = Vec::new();
        for f in &info.fields {
            if let Some(i) = named.iter().position(|(g, _)| **g == **f) {
                named2.push(named.remove(i));
            } else {
                named2.push((f.to_string(), AArg::Syn(&defaults[di])));
                di += 1;
            }
        }
        args.clear();
        self.apply_args(ct, cty, args, named2, None, exp.as_ref(), false, pos)
    }

    // ---- instances --------------------------------------------------------------------

    /// As Lean does, a `let` without a type fixes the type of its numerals
    /// now (`Nat` by default) when that type is still a hole in the
    /// `let`'s type: `let s := HashSet.ofList [1, 2]` is a `HashSet Nat`.
    /// Otherwise the holes of a chain of such lets pile up, each over the
    /// locals before it, and elaboration takes exponential time.
    pub(crate) fn default_let_numerals(&mut self, ty: &Expr) -> EResult<()> {
        if !self.m.instantiate(ty).has_mvar() {
            return Ok(());
        }
        self.synthesize(false)?;
        loop {
            let t = self.m.instantiate(ty);
            if self.m.first_unassigned(&t).is_none() {
                return Ok(());
            }
            let goals: Vec<(Expr, Pos)> = self
                .pending_inst
                .iter()
                .map(|p| (p.ty.clone(), p.pos))
                .collect();
            let mut defaulted = false;
            'passes: for (class, arity, ty) in NUMERAL_DEFAULTS {
                for (pty, pos) in &goals {
                    let goal = self.m.instantiate(pty);
                    let (h, args) = goal.unfold_apps();
                    if h.const_name().map(|n| &**n) != Some(class) || args.len() != arity {
                        continue;
                    }
                    let Kind::MVar(id) = args[0].head().kind() else {
                        continue;
                    };
                    if !crate::meta::mentions_mvar(&t, *id) {
                        continue;
                    }
                    let d = Expr::cnst(ty.into(), vec![]);
                    if self.defeq(&args[0], &d, *pos)? {
                        defaulted = true;
                        break 'passes;
                    }
                }
            }
            if !defaulted {
                return Ok(());
            }
            self.synthesize(false)?;
        }
    }

    /// Solves pending numerals, instances and postponed problems. With
    /// `last`, everything must be solved.
    pub fn synthesize(&mut self, last: bool) -> EResult<()> {
        let mut force = false;
        loop {
            let mut progress = false;
            // Instances whose goal has no holes.
            let insts = std::mem::take(&mut self.pending_inst);
            for p in insts {
                // Asked for by an attempt that was rolled back.
                if let Kind::MVar(id) = p.hole.head().kind() {
                    if self.m.is_dead(*id) {
                        continue;
                    }
                }
                let h = self.m.instantiate(&p.hole);
                if !is_flex(&h) {
                    // Solved by unification: fine.
                    progress = true;
                    continue;
                }
                let mut goal = self.m.instantiate(&p.ty);
                if self.m.first_unassigned(&self.mask_outs(&goal)).is_some() {
                    // A class's own instance parameters (`[Mul R]` in
                    // `CommRing R`) left as holes: search for them first.
                    let (_, args) = goal.unfold_apps();
                    for a in args.iter().filter(|a| is_flex(a)) {
                        let saved = std::mem::replace(&mut self.m.live, p.ctx.clone());
                        let aty = self.infer(a, p.pos).map(|t| self.m.instantiate(&t));
                        let fill = match aty {
                            Ok(aty)
                                if self.m.first_unassigned(&aty).is_none()
                                    && aty
                                        .head()
                                        .const_name()
                                        .is_some_and(|c| self.st.classes.contains(c)) =>
                            {
                                self.synth(&aty, &p.ctx, 0, p.pos)?
                            }
                            _ => None,
                        };
                        self.m.live = saved;
                        if let Some(v) = fill {
                            if self.defeq(a, &v, p.pos)? {
                                progress = true;
                            }
                        }
                    }
                    goal = self.m.instantiate(&p.ty);
                }
                if self.m.first_unassigned(&self.mask_outs(&goal)).is_some() && !force {
                    self.pending_inst.push(p);
                    continue;
                }
                // Search in the instance's own context: its holes may
                // mention locals that are out of scope by now.
                let saved = std::mem::replace(&mut self.m.live, p.ctx.clone());
                let r = self.synth(&goal, &p.ctx, 0, p.pos);
                self.m.live = saved;
                match r? {
                    Some(v) => {
                        if !self.defeq(&p.hole, &v, p.pos)? {
                            return err(
                                p.pos,
                                format!("instance mismatch for `{}`", self.show(&goal)),
                            );
                        }
                        progress = true;
                    }
                    None => {
                        if force {
                            return err(
                                p.pos,
                                format!("failed to synthesize instance `{}`", self.show(&goal)),
                            );
                        }
                        self.pending_inst.push(p);
                    }
                }
            }
            let r = self.m.process_postponed();
            match merr(self.decl_pos, r)? {
                Ok(()) => {}
                Err((a, b)) => {
                    return err(
                        self.decl_pos,
                        format!(
                            "type mismatch:\n  {}\nis not definitionally equal to\n  {}",
                            self.show(&a),
                            self.show(&b)
                        ),
                    )
                }
            }
            if progress {
                continue;
            }
            if last && !force && !self.m.postponed.is_empty() && !self.m.approx {
                let before = self.m.postponed.len();
                self.m.approx = true;
                let r = self.m.process_postponed();
                self.m.approx = false;
                if let Err((a, b)) = merr(self.decl_pos, r)? {
                    return err(
                        self.decl_pos,
                        format!(
                            "type mismatch:\n  {}\nis not definitionally equal to\n  {}",
                            self.show(&a),
                            self.show(&b)
                        ),
                    );
                }
                if self.m.postponed.len() < before {
                    continue;
                }
            }
            if last && !force {
                // Default numerals to `Nat`.
                let mut defaulted = false;
                let goals: Vec<(Expr, Pos)> = self
                    .pending_inst
                    .iter()
                    .map(|p| (p.ty.clone(), p.pos))
                    .collect();
                'passes: for (class, arity, ty) in NUMERAL_DEFAULTS {
                    for (pty, ppos) in &goals {
                        let goal = self.m.instantiate(pty);
                        let (h, args) = goal.unfold_apps();
                        if h.const_name().map(|n| &**n) == Some(class)
                            && args.len() == arity
                            && is_flex(&args[0])
                        {
                            let t = Expr::cnst(ty.into(), vec![]);
                            if self.defeq(&args[0], &t, *ppos)? {
                                defaulted = true;
                                break 'passes;
                            }
                        }
                    }
                }
                if defaulted {
                    continue;
                }
                if !self.pending_inst.is_empty() {
                    force = true;
                    continue;
                }
                if let Some((a, b)) = self.m.postponed.first().cloned() {
                    return err(
                        self.decl_pos,
                        format!(
                            "could not infer: `{}` =?= `{}` (add type annotations)",
                            self.show(&a),
                            self.show(&b)
                        ),
                    );
                }
            }
            return Ok(());
        }
    }

    /// Instance search, deterministic: local instances innermost first, then
    /// global instances latest first.
    pub fn synth(
        &mut self,
        goal: &Expr,
        ctx: &[u64],
        depth: usize,
        pos: Pos,
    ) -> EResult<Option<Expr>> {
        if depth > 16 {
            return Ok(None);
        }
        // A goal without holes at the top of a search, with no local that
        // could answer it, has the same answer as long as the instances and
        // what selects among them (scoping, priorities, opens, the
        // namespace, the declaration's `unfolding`) are unchanged. Locals
        // in the goal (`Decidable (x < y)`) are abstracted: the search
        // treats a local with a closed type and no value as opaque, so the
        // answer for other such locals of the same types is the same term
        // with them in place. The key holds those types.
        if depth == 0 && !self.synth_out_fresh {
            let g = self.m.instantiate(goal);
            if !g.has_mvar() {
                let mut ids = Vec::new();
                crate::meta::collect_fvars(&g, &mut ids);
                let mut tys = Vec::with_capacity(ids.len());
                let mut ok = true;
                for id in &ids {
                    match self.m.locals.get(id) {
                        Some(d) if d.val.is_none() => {
                            let t = self.m.instantiate(&d.ty);
                            if t.has_fvar() || t.has_mvar() {
                                ok = false;
                                break;
                            }
                            tys.push(t);
                        }
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                let class = g.head().const_name().cloned();
                let local = ctx.iter().any(|id| {
                    let d = &self.m.locals[id];
                    d.info == BinderInfo::Instance
                        || (class.is_some() && d.ty.head().const_name() == class.as_ref())
                });
                if ok && !local {
                    let abs = g.abstract_fvars(&ids);
                    tys.push(abs);
                    let key = (
                        self.synth_fingerprint(),
                        Expr::apps(Expr::bvar(u32::MAX >> 1), tys),
                        self.m.unfold.clone(),
                    );
                    let xs: Vec<Expr> = ids.iter().map(|i| Expr::fvar(*i)).collect();
                    if let Some(v) = self.st.synth_cache.borrow().get(&key) {
                        return Ok(Some(v.instantiate(&xs)));
                    }
                    let r = self.synth_search(&g, ctx, depth, pos)?;
                    if let Some(v) = &r {
                        let v = self.m.instantiate(v);
                        let va = v.abstract_fvars(&ids);
                        if !va.has_mvar() && !va.has_fvar() {
                            self.st.synth_cache.borrow_mut().insert(key, va);
                            return Ok(Some(v));
                        }
                    }
                    return Ok(r);
                }
            }
        }
        self.synth_search(goal, ctx, depth, pos)
    }

    /// Everything about the instance state an instance search reads.
    fn synth_fingerprint(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let st = &self.st;
        let mut h = lee_core::fxhash::FxHasher::default();
        st.instances
            .values()
            .map(|v| v.len())
            .sum::<usize>()
            .hash(&mut h);
        st.instances.len().hash(&mut h);
        st.inst_prio.len().hash(&mut h);
        st.inst_scoped.len().hash(&mut h);
        st.classes.len().hash(&mut h);
        st.out_params.len().hash(&mut h);
        st.opens.hash(&mut h);
        st.ns.hash(&mut h);
        h.finish()
    }

    fn synth_search(
        &mut self,
        goal: &Expr,
        ctx: &[u64],
        depth: usize,
        pos: Pos,
    ) -> EResult<Option<Expr>> {
        let goal = self.m.instantiate(goal);
        let mut class = goal.head().const_name().cloned();
        if !class
            .as_ref()
            .map(|c| self.st.classes.contains(c))
            .unwrap_or(false)
        {
            let w = self.whnf(&goal, pos)?;
            if let Kind::Pi(b, d, body) = w.kind() {
                // `DecidableEq α` unfolds to `∀ a b, Decidable (a = b)`.
                let x = self
                    .m
                    .push_local_m(&b.name, d.clone(), None, b.info, b.mult);
                let mut ctx2 = ctx.to_vec();
                ctx2.push(Meta::fvar_id(&x));
                let r = self.synth(&body.instantiate1(&x), &ctx2, depth + 1, pos);
                let r = r.map(|o| o.map(|v| self.m.mk_lam(std::slice::from_ref(&x), v)));
                self.m.pop_locals(1);
                return r;
            }
            class = w.head().const_name().cloned();
        }
        let Some(class) = class else { return Ok(None) };
        // Out-params: search with fresh holes there, then unify.
        if let Some(outs) = self.st.out_params.get(&class).cloned() {
            let (h, args) = goal.unfold_apps();
            // The out-arguments are searched with holes of their own (made
            // here, so not again one level down), then unified: a value or
            // a hole of the caller's (`?m Γ`) is not matched against the
            // instance directly.
            let fresh = std::mem::replace(&mut self.synth_out_fresh, false);
            if !fresh {
                let mut args2 = args.clone();
                for i in &outs {
                    if let Some(a) = args.get(*i) {
                        let t = self.infer(a, pos)?;
                        args2[*i] = self.m.new_mvar(t, MOrigin::Natural);
                    }
                }
                let goal2 = Expr::apps(h.clone(), args2);
                let mk = self.m.mark();
                self.synth_out_fresh = true;
                let r = self.synth(&goal2, ctx, depth, pos);
                self.synth_out_fresh = false;
                return match r? {
                    Some(v) => {
                        let g2 = self.m.instantiate(&goal2);
                        if self.defeq(&goal, &g2, pos)? {
                            Ok(Some(v))
                        } else {
                            self.m.rollback(mk);
                            Ok(None)
                        }
                    }
                    None => Ok(None),
                };
            }
        }
        // Local instances.
        for id in ctx.iter().rev() {
            let d = &self.m.locals[id];
            if d.info != BinderInfo::Instance && !self.st.classes.contains(&class) {
                continue;
            }
            let ty = self.m.instantiate(&d.ty);
            if ty.head().const_name() != Some(&class) {
                // `[DecidableEq α]` is `∀ a b, Decidable (a = b)`: apply it.
                if d.info != BinderInfo::Instance {
                    continue;
                }
                let mut w = self.whnf(&ty, pos)?;
                if !matches!(w.kind(), Kind::Pi(..)) {
                    continue;
                }
                let mk = self.m.mark();
                let mut t = Expr::fvar(*id);
                while let Kind::Pi(_, dom, body) = w.kind() {
                    let h = self.m.new_mvar(dom.clone(), MOrigin::Natural);
                    t = Expr::app(t, h.clone());
                    w = body.instantiate1(&h);
                    if !matches!(w.kind(), Kind::Pi(..)) {
                        w = self.whnf(&w, pos)?;
                    }
                }
                if w.head().const_name() == Some(&class)
                    && self.defeq(&w, &goal, pos)?
                    && self.same_goal(&goal)
                {
                    let t = self.m.instantiate(&t);
                    if self.m.first_unassigned(&t).is_none() {
                        return Ok(Some(t));
                    }
                }
                self.m.rollback(mk);
                continue;
            }
            let mk = self.m.mark();
            if self.defeq(&ty, &goal, pos)? && self.same_goal(&goal) {
                return Ok(Some(Expr::fvar(*id)));
            }
            self.m.rollback(mk);
        }
        let mut insts = self.st.instances.get(&class).cloned().unwrap_or_default();
        insts.retain(|i| match self.st.inst_scoped.get(i) {
            None => true,
            Some(ns) => {
                self.st.opens.iter().any(|o| o == ns)
                    || self.st.ns == *ns
                    || self.st.ns.starts_with(&format!("{ns}."))
            }
        });
        insts.reverse();
        // Higher priority first; among equals, the latest first.
        insts.sort_by_key(|i| std::cmp::Reverse(*self.st.inst_prio.get(i).unwrap_or(&1000)));
        // Problems postponed before this search are not its own.
        let postponed0 = self.m.postponed.len();
        for inst in insts.iter() {
            let mk = self.m.mark();
            let (mut t, mut ty) = self.const_term(inst, None, pos)?;
            let mut subgoals = Vec::new();
            loop {
                while let Kind::Pi(b, d, body) = ty.kind() {
                    let h = self.m.new_mvar(d.clone(), MOrigin::Natural);
                    if b.info == BinderInfo::Instance {
                        subgoals.push((h.clone(), d.clone()));
                    }
                    t = Expr::app(t, h.clone());
                    ty = body.instantiate1(&h);
                }
                // `instance : DecidableEq T`: its type unfolds to a Pi (#14).
                match crate::decls::unfold_abbrev_head(self.st, &ty) {
                    Some(u) => ty = u,
                    None => break,
                }
            }
            let d1 = self.defeq_inst(&ty, &goal, &class, pos)?;
            if d1 && self.same_goal(&goal) && self.m.postponed.len() <= postponed0 {
                let mut ok = true;
                for (h, d) in subgoals {
                    let d = self.m.instantiate(&d);
                    match self.synth(&d, ctx, depth + 1, pos)? {
                        Some(v) if self.defeq(&h, &v, pos)? => {}
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    let t = self.m.instantiate(&t);
                    if self.m.first_unassigned(&t).is_none() {
                        return Ok(Some(t));
                    }
                }
            }
            self.m.rollback(mk);
        }
        Ok(None)
    }
}

impl<'a> Elab<'a> {
    /// An instance's type against the goal: the out-params last, once the
    /// other arguments have fixed them (`?a =?= ?n` alone would wait).
    fn defeq_inst(&mut self, ty: &Expr, goal: &Expr, class: &Name, pos: Pos) -> EResult<bool> {
        let Some(outs) = self.st.out_params.get(class).cloned() else {
            return self.defeq(ty, goal, pos);
        };
        let (h1, a1) = ty.unfold_apps();
        let (h2, a2) = goal.unfold_apps();
        if a1.len() != a2.len() || !self.defeq(&h1, &h2, pos)? {
            return self.defeq(ty, goal, pos);
        }
        for pass in [false, true] {
            for i in 0..a1.len() {
                if outs.contains(&i) == pass && !self.defeq(&a1[i], &a2[i], pos)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// The goal was not refined by the search, except in its out-params.
    fn same_goal(&self, goal: &Expr) -> bool {
        let g = self.m.instantiate(goal);
        self.mask_outs(&g) == self.mask_outs(goal)
    }

    /// The goal with its out-param arguments replaced by `Prop` (and the
    /// class's universe levels, which the out-params' types may fix, gone).
    pub fn mask_outs(&self, goal: &Expr) -> Expr {
        let (h, args) = goal.unfold_apps();
        let Some(outs) = h.const_name().and_then(|c| self.st.out_params.get(c)) else {
            return goal.clone();
        };
        let h = Expr::cnst(h.const_name().unwrap().clone(), vec![]);
        let args: Vec<Expr> = args
            .iter()
            .enumerate()
            .map(|(i, a)| {
                if outs.contains(&i) {
                    Expr::sort(lee_core::Level::Zero)
                } else {
                    a.clone()
                }
            })
            .collect();
        Expr::apps(h, args)
    }
}

pub fn mult_of(m: ast::Mult) -> lee_core::expr::Mult {
    match m {
        ast::Mult::Zero => lee_core::expr::Mult::Zero,
        ast::Mult::One => lee_core::expr::Mult::One,
        ast::Mult::Many => lee_core::expr::Mult::Many,
    }
}

pub fn binder_info(k: ast::BinderKind) -> BinderInfo {
    match k {
        ast::BinderKind::Explicit => BinderInfo::Default,
        ast::BinderKind::Implicit => BinderInfo::Implicit,
        ast::BinderKind::Instance => BinderInfo::Instance,
    }
}

/// Replaces occurrences of `from` (syntactically) by `to`.
/// `replace_term` that leaves holes (`?m Γ`) alone: their spines are
/// their context, not occurrences (Lean's holes are not applied to their
/// context, so its `rw` never rewrites in them).
pub fn replace_term_skip_holes(e: &Expr, from: &Expr, to: &Expr) -> Expr {
    if e == from {
        return to.clone();
    }
    if matches!(e.head().kind(), Kind::MVar(_)) {
        return e.clone();
    }
    match e.kind() {
        Kind::App(f, a) => Expr::app(
            replace_term_skip_holes(f, from, to),
            replace_term_skip_holes(a, from, to),
        ),
        Kind::Lam(b, t, body) if from.is_closed() => Expr::lam(
            b.clone(),
            replace_term_skip_holes(t, from, to),
            replace_term_skip_holes(body, from, to),
        ),
        Kind::Pi(b, t, body) if from.is_closed() => Expr::pi(
            b.clone(),
            replace_term_skip_holes(t, from, to),
            replace_term_skip_holes(body, from, to),
        ),
        _ => e.clone(),
    }
}

pub fn replace_term(e: &Expr, from: &Expr, to: &Expr) -> Expr {
    if e == from {
        return to.clone();
    }
    match e.kind() {
        Kind::App(f, a) => Expr::app(replace_term(f, from, to), replace_term(a, from, to)),
        Kind::Lam(b, t, body) => {
            if from.is_closed() {
                Expr::lam(
                    b.clone(),
                    replace_term(t, from, to),
                    replace_term(body, from, to),
                )
            } else {
                e.clone()
            }
        }
        Kind::Pi(b, t, body) => {
            if from.is_closed() {
                Expr::pi(
                    b.clone(),
                    replace_term(t, from, to),
                    replace_term(body, from, to),
                )
            } else {
                e.clone()
            }
        }
        _ => e.clone(),
    }
}

/// `'c'` is `Char.mk n`.
pub fn char_lit(c: char) -> Expr {
    Expr::app(
        Expr::cnst("Char.mk".into(), vec![]),
        Expr::nat(BigNat::from_u64(c as u64)),
    )
}

/// `"ab"` is `String.mk [Char.mk 97, Char.mk 98]`.
pub fn string_lit(s: &str) -> Expr {
    let ch = Expr::cnst("Char".into(), vec![]);
    let mut l = Expr::app(Expr::cnst("List.nil".into(), vec![Level::Zero]), ch.clone());
    for c in s.chars().rev() {
        l = Expr::apps(
            Expr::cnst("List.cons".into(), vec![Level::Zero]),
            [ch.clone(), char_lit(c), l],
        );
    }
    Expr::app(Expr::cnst("String.mk".into(), vec![]), l)
}

/// Reduces every application whose head is a λ.
pub fn beta_lams(e: &Expr) -> Expr {
    if !has_lam_app(e) {
        return e.clone();
    }
    match e.kind() {
        Kind::App(..) => {
            let (h, args) = e.unfold_apps();
            let args: Vec<Expr> = args.iter().map(beta_lams).collect();
            if matches!(h.kind(), Kind::Lam(..)) {
                beta_lams(&crate::tactic::head_beta(&Expr::apps(h.clone(), args)))
            } else {
                Expr::apps(beta_lams(&h), args)
            }
        }
        Kind::Lam(b, d, body) => Expr::lam(b.clone(), beta_lams(d), beta_lams(body)),
        Kind::Pi(b, d, body) => Expr::pi(b.clone(), beta_lams(d), beta_lams(body)),
        Kind::Let(n, t, v, body) => {
            Expr::let_(n.clone(), beta_lams(t), beta_lams(v), beta_lams(body))
        }
        _ => e.clone(),
    }
}

fn has_lam_app(e: &Expr) -> bool {
    match e.kind() {
        Kind::App(f, a) => matches!(f.kind(), Kind::Lam(..)) || has_lam_app(f) || has_lam_app(a),
        Kind::Lam(_, d, b) | Kind::Pi(_, d, b) => has_lam_app(d) || has_lam_app(b),
        Kind::Let(_, t, v, b) => has_lam_app(t) || has_lam_app(v) || has_lam_app(b),
        _ => false,
    }
}
