//! Metavariables, the local context, weak head normalization and
//! unification: the elaborator's own type theory engine. It is untrusted:
//! every term it builds goes through the kernel.
//!
//! Metavariables are closed: a hole in a context `Γ` is `?m Γ`, where `?m`
//! has type `Π Γ, T` (the "spine" representation). Assigning `?m` is then
//! higher-order pattern unification, and abstracting a local never meets a
//! metavariable that hides it.

use lee_core::bignum::BigNat;
use lee_core::env::{DeclKind, Environment, Transparency};
use lee_core::expr::Mult;
use lee_core::expr::{Binder, BinderInfo, Expr, Kind};
use lee_core::level::{Level, Name};
use lee_core::tc::{names, nat_offset};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub type MResult<T> = Result<T, String>;

#[derive(Clone, Debug)]
pub struct LocalDecl {
    pub name: Name,
    pub ty: Expr,
    pub val: Option<Expr>,
    pub info: BinderInfo,
    pub mult: Mult,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MOrigin {
    /// Made by the elaborator; must be solved by unification.
    Natural,
    /// `_` written by the user.
    Hole,
    /// `?x` written by the user: always reported with its goal.
    Named(String),
    /// An instance argument, solved by instance search.
    Instance,
}

#[derive(Clone, Debug)]
pub struct MVarDecl {
    pub ty: Expr,
    pub val: Option<Expr>,
    pub origin: MOrigin,
    /// Where it was made (line, col) and the live context there (for goals).
    pub pos: (u32, u32),
    pub ctx: Vec<u64>,
}

enum Trail {
    Term(u64),
    Level(u64),
}

/// A point to roll back to.
#[derive(Clone, Copy)]
pub struct Mark {
    trail: usize,
    postponed: usize,
    lpostponed: usize,
    nmvars: usize,
}

pub struct Meta<'e> {
    /// First-order approximation `?m a =?= f b` ⇒ `?m =?= f`, `a =?= b`:
    /// only when elaboration is otherwise stuck.
    pub approx: bool,
    pub env: &'e Environment,
    pub locals: HashMap<u64, LocalDecl>,
    /// The live local context, outermost first.
    pub live: Vec<u64>,
    next_fvar: u64,
    pub mvars: Vec<MVarDecl>,
    pub lmvars: Vec<Option<Level>>,
    trail: Vec<Trail>,
    /// Definitions that unfold here besides abbrevs.
    pub unfold: Vec<Name>,
    /// Every definition unfolds (evaluating a `run_tac` program).
    pub unfold_all: bool,
    /// Lean's reducible transparency: only abbreviations and instances
    /// unfold, and `Nat` literals are not computed (the `rfl` after `rw`).
    pub reducible_only: bool,
    /// With `unfold_all`: the definitions unfolded only because of it.
    pub unfold_log: std::cell::RefCell<Vec<Name>>,
    /// Values of constants with their universe arguments, already
    /// instantiated (keyed by the constant node, whose hash is stored).
    inst_values: std::cell::RefCell<lee_core::fxhash::FxHashMap<Expr, Expr>>,
    /// Results of `is_def_eq` on terms without holes, under the
    /// transparency settings in the key (see `is_def_eq_impl`).
    defeq_cache: lee_core::fxhash::FxHashMap<(Expr, Expr, u64), bool>,
    whnf_depth: u32,
    /// Let-bound locals that weak head normalization must not unfold.
    pub opaque: HashSet<u64>,
    /// Unification problems that were not patterns yet: (lhs, rhs).
    pub postponed: Vec<(Expr, Expr)>,
    /// Ranges of metavariable ids made after a mark later rolled back.
    pub dead: Vec<(usize, usize)>,
    pub lpostponed: Vec<(Level, Level)>,
    pub cur_pos: (u32, u32),
    fuel: u64,
    /// Declaration order, for lazy delta: later definitions unfold first.
    /// Weak head normal forms of terms without holes (and with none in
    /// their result): valid while `unfold` and `opaque` are what they were
    /// when it was filled (`whnf_cache_for`) and no assignment is undone.
    /// Local ids are never reused, so open terms may be cached too.
    whnf_cache: HashMap<Expr, Expr>,
    whnf_cache_for: (Vec<Name>, usize),
}

impl<'e> Meta<'e> {
    pub fn new(env: &'e Environment, unfold: Vec<Name>) -> Self {
        Meta {
            approx: false,
            env,
            locals: HashMap::new(),
            live: Vec::new(),
            next_fvar: 0,
            mvars: Vec::new(),
            lmvars: Vec::new(),
            trail: Vec::new(),
            unfold,
            unfold_all: false,
            reducible_only: false,
            unfold_log: std::cell::RefCell::new(Vec::new()),
            inst_values: Default::default(),
            defeq_cache: Default::default(),
            whnf_depth: 0,
            opaque: HashSet::new(),
            postponed: Vec::new(),
            dead: Vec::new(),
            lpostponed: Vec::new(),
            cur_pos: (0, 0),
            fuel: 20_000_000,
            whnf_cache: HashMap::new(),
            whnf_cache_for: (Vec::new(), 0),
        }
    }

    pub fn fuel_left(&self) -> u64 {
        self.fuel
    }

    pub fn set_fuel(&mut self, fuel: u64) {
        self.fuel = fuel;
    }

    fn tick(&mut self) -> MResult<()> {
        if self.fuel == 0 {
            return Err("the elaborator's step limit was met (deterministic timeout)".into());
        }
        self.fuel -= 1;
        Ok(())
    }

    // ---- locals ---------------------------------------------------------

    /// Makes a local and puts it at the end of the live context.
    pub fn push_local(
        &mut self,
        name: &str,
        ty: Expr,
        val: Option<Expr>,
        info: BinderInfo,
    ) -> Expr {
        self.push_local_m(name, ty, val, info, Mult::Many)
    }

    pub fn push_local_m(
        &mut self,
        name: &str,
        ty: Expr,
        val: Option<Expr>,
        info: BinderInfo,
        mult: Mult,
    ) -> Expr {
        let id = self.next_fvar;
        self.next_fvar += 1;
        self.locals.insert(
            id,
            LocalDecl {
                name: name.into(),
                ty,
                val,
                info,
                mult,
            },
        );
        self.live.push(id);
        Expr::fvar(id)
    }

    pub fn set_mult(&mut self, fv: &Expr, mult: Mult) {
        if let Some(d) = self.locals.get_mut(&Self::fvar_id(fv)) {
            d.mult = mult;
        }
    }

    pub fn fvar_id(e: &Expr) -> u64 {
        match e.kind() {
            Kind::FVar(id) => *id,
            _ => panic!("not a local"),
        }
    }

    pub fn decl(&self, fv: &Expr) -> &LocalDecl {
        &self.locals[&Self::fvar_id(fv)]
    }

    /// `Π xs, body` (or `λ`), abstracting the locals `xs`; let-bound locals
    /// become `let`s.
    pub fn mk_binding(&self, xs: &[Expr], body: Expr, pi: bool) -> Expr {
        self.mk_binding_m(xs, body, pi, true)
    }

    /// A motive or other type-level lambda: its binders are unrestricted,
    /// whatever the multiplicities of the locals.
    pub fn mk_motive(&self, xs: &[Expr], body: Expr) -> Expr {
        self.mk_binding_m(xs, body, false, false)
    }

    fn mk_binding_m(&self, xs: &[Expr], body: Expr, pi: bool, keep_mult: bool) -> Expr {
        let ids: Vec<u64> = xs.iter().map(Self::fvar_id).collect();
        let mut r = body.abstract_fvars(&ids);
        for (i, id) in ids.iter().enumerate().rev() {
            let d = &self.locals[id];
            let ty = self.instantiate(&d.ty).abstract_fvars(&ids[..i]);
            r = match &d.val {
                Some(v) => Expr::let_(
                    d.name.clone(),
                    ty,
                    self.instantiate(v).abstract_fvars(&ids[..i]),
                    r,
                ),
                None => {
                    let b = Binder {
                        name: d.name.clone(),
                        mult: if keep_mult {
                            d.mult
                        } else {
                            lee_core::expr::Mult::Many
                        },
                        info: d.info,
                    };
                    if pi {
                        Expr::pi(b, ty, r)
                    } else {
                        Expr::lam(b, ty, r)
                    }
                }
            };
        }
        r
    }
    pub fn mk_pi(&self, xs: &[Expr], body: Expr) -> Expr {
        self.mk_binding(xs, body, true)
    }
    pub fn mk_lam(&self, xs: &[Expr], body: Expr) -> Expr {
        self.mk_binding(xs, body, false)
    }

    /// The live locals as terms.
    pub fn live_fvars(&self) -> Vec<Expr> {
        self.live.iter().map(|id| Expr::fvar(*id)).collect()
    }

    // ---- metavariables -----------------------------------------------------

    pub fn mark(&self) -> Mark {
        Mark {
            trail: self.trail.len(),
            postponed: self.postponed.len(),
            lpostponed: self.lpostponed.len(),
            nmvars: self.mvars.len(),
        }
    }

    /// A metavariable made after a mark that was rolled back: nothing
    /// still in use mentions it.
    pub fn is_dead(&self, id: u64) -> bool {
        let id = id as usize;
        self.dead.iter().any(|&(a, b)| a <= id && id < b)
    }

    pub fn rollback(&mut self, m: Mark) {
        if self.trail.len() > m.trail {
            self.whnf_cache.clear();
        }
        while self.trail.len() > m.trail {
            match self.trail.pop().unwrap() {
                Trail::Term(id) => self.mvars[id as usize].val = None,
                Trail::Level(id) => self.lmvars[id as usize] = None,
            }
        }
        self.postponed.truncate(m.postponed);
        self.lpostponed.truncate(m.lpostponed);
        // The holes made since are dead: problems queued on them (an
        // instance a failed attempt asked for) go too (leemath #35, #47).
        if self.mvars.len() > m.nmvars {
            let r = (m.nmvars, self.mvars.len());
            if let Some(last) = self.dead.last_mut() {
                if last.0 <= r.0 && r.0 <= last.1 {
                    last.1 = last.1.max(r.1);
                    return;
                }
            }
            if !self.dead.iter().any(|&(a, b)| a <= r.0 && r.1 <= b) {
                self.dead.push(r);
            }
        }
    }

    /// A new hole of type `ty` in the live context: `?m Γ`.
    pub fn new_mvar(&mut self, ty: Expr, origin: MOrigin) -> Expr {
        // Only locals the type may mention can appear in the spine's types;
        // keep the whole live context, the simplest correct choice.
        let ctx = self.live.clone();
        let xs: Vec<Expr> = ctx.iter().map(|id| Expr::fvar(*id)).collect();
        // A let-bound local is passed as an argument: its value is known
        // outside, so the hole's type abstracts it like a parameter.
        let ids: Vec<u64> = ctx.clone();
        let mut mty = self.instantiate(&ty).abstract_fvars(&ids);
        for (i, id) in ids.iter().enumerate().rev() {
            let d = &self.locals[id];
            let b = Binder {
                name: d.name.clone(),
                mult: lee_core::expr::Mult::Many,
                info: BinderInfo::Default,
            };
            mty = Expr::pi(b, self.instantiate(&d.ty).abstract_fvars(&ids[..i]), mty);
        }
        let id = self.mvars.len() as u64;
        self.mvars.push(MVarDecl {
            ty: mty,
            val: None,
            origin,
            pos: self.cur_pos,
            ctx,
        });
        Expr::apps(Expr::mvar(id), xs)
    }

    /// Pruning: each unassigned hole `?m Γ` in `e` whose context holds a
    /// local of `drop` it cannot depend on (neither its type nor the other
    /// locals' types mention it) becomes `?m' (Γ without drop)`. A `match`
    /// does this for its discriminants, so that an unknown result type does
    /// not turn into a motive depending on them (as Lean, whose holes are
    /// not applied to their context, never abstracts them).
    pub fn prune(&mut self, e: &Expr, drop: &[u64]) {
        let e = self.instantiate(e);
        let mut ms = vec![];
        collect_mvars(&e, &mut ms);
        ms.sort_unstable();
        ms.dedup();
        for id in ms {
            let d = &self.mvars[id as usize];
            if d.val.is_some() || !d.ctx.iter().any(|x| drop.contains(x)) {
                continue;
            }
            let ctx = d.ctx.clone();
            // The hole's type over its context, and the binders.
            let mut ty = d.ty.clone();
            let mut binders = Vec::new();
            for x in &ctx {
                match ty.kind() {
                    Kind::Pi(b, t, body) => {
                        binders.push((b.clone(), t.clone()));
                        ty = body.instantiate1(&Expr::fvar(*x));
                    }
                    _ => break,
                }
            }
            if binders.len() != ctx.len() {
                continue;
            }
            let ty = self.instantiate(&ty);
            let keep: Vec<u64> = ctx.iter().copied().filter(|x| !drop.contains(x)).collect();
            let blocked = drop.iter().any(|x| ty.mentions_fvar(*x))
                || keep.iter().any(|k| {
                    let t = self.instantiate(&self.locals[k].ty);
                    let v = self.locals[k].val.as_ref().map(|v| self.instantiate(v));
                    drop.iter().any(|x| {
                        t.mentions_fvar(*x) || v.as_ref().is_some_and(|v| v.mentions_fvar(*x))
                    })
                });
            if blocked {
                continue;
            }
            let origin = d.origin.clone();
            let saved = std::mem::replace(&mut self.live, keep);
            let fresh = self.new_mvar(ty, origin);
            self.live = saved;
            let mut val = fresh.abstract_fvars(&ctx);
            for (b, t) in binders.into_iter().rev() {
                val = Expr::lam(b, t, val);
            }
            self.assign(id, val);
        }
    }

    pub fn new_type_mvar(&mut self) -> Expr {
        let l = self.new_level_mvar();
        self.new_mvar(Expr::sort(l), MOrigin::Natural)
    }

    pub fn new_level_mvar(&mut self) -> Level {
        let id = self.lmvars.len() as u64;
        self.lmvars.push(None);
        Level::MVar(id)
    }

    pub fn assign(&mut self, id: u64, v: Expr) {
        if std::env::var("LEE_DEBUG").is_ok() {
            // Reachable holes through assignments.
            let mut seen = vec![];
            let mut todo = vec![v.clone()];
            while let Some(e) = todo.pop() {
                let mut ms = vec![];
                collect_mvars(&e, &mut ms);
                for m in ms {
                    if m == id {
                        let chain: Vec<String> = seen
                            .iter()
                            .map(|m| {
                                format!(
                                    "?m{m} := {:?}",
                                    self.mvars[*m as usize].val.as_ref().map(|x| self.show(x))
                                )
                            })
                            .collect();
                        panic!(
                            "cyclic assignment ?m{id} := {} (was {:?}); {chain:?}",
                            self.show(&v),
                            self.mvars[id as usize].val.as_ref().map(|x| self.show(x))
                        );
                    }
                    if !seen.contains(&m) {
                        seen.push(m);
                        if let Some(x) = &self.mvars[m as usize].val {
                            todo.push(x.clone());
                        }
                    }
                }
            }
        }
        self.mvars[id as usize].val = Some(v);
        self.trail.push(Trail::Term(id));
    }
    fn assign_level(&mut self, id: u64, l: Level) {
        self.lmvars[id as usize] = Some(l);
        self.trail.push(Trail::Level(id));
    }

    pub fn is_assigned(&self, id: u64) -> bool {
        self.mvars[id as usize].val.is_some()
    }

    pub fn inst_level(&self, l: &Level) -> Level {
        if !l.has_mvar() {
            return l.clone();
        }
        match l {
            Level::MVar(id) => match &self.lmvars[*id as usize] {
                Some(v) => self.inst_level(v),
                None => l.clone(),
            },
            Level::Succ(a) => Level::succ(self.inst_level(a)),
            Level::Max(a, b) => Level::max(self.inst_level(a), self.inst_level(b)),
            Level::IMax(a, b) => Level::imax(self.inst_level(a), self.inst_level(b)),
            _ => l.clone(),
        }
    }

    /// Replaces every assigned metavariable, beta-reducing what that exposes.
    pub fn instantiate(&self, e: &Expr) -> Expr {
        if !e.has_mvar() {
            return e.clone();
        }
        // Small terms: no memo table.
        match e.kind() {
            Kind::MVar(id) => match &self.mvars[*id as usize].val {
                Some(v) => return self.instantiate(v),
                None => return e.clone(),
            },
            Kind::Sort(l) => return Expr::sort(self.inst_level(l)),
            Kind::Const(n, ls) => {
                return Expr::cnst(n.clone(), ls.iter().map(|l| self.inst_level(l)).collect())
            }
            _ => {}
        }
        self.inst_go(e, &mut Default::default())
    }

    /// `instantiate`, with `seen` holding the results for the subterms
    /// already done. Elaboration shares subterms (a hole's value is used at
    /// each of its occurrences), and walking the term as a tree costs
    /// exponentially more than the graph it is (leeai's rstat tests).
    fn inst_go(&self, e: &Expr, seen: &mut lee_core::fxhash::FxHashMap<Expr, Expr>) -> Expr {
        if !e.has_mvar() {
            return e.clone();
        }
        let leaf = matches!(e.kind(), Kind::Sort(_) | Kind::Const(..));
        if !leaf {
            if let Some(r) = seen.get(e) {
                return r.clone();
            }
        }
        let r = match e.kind() {
            Kind::MVar(id) => match &self.mvars[*id as usize].val {
                Some(v) => self.inst_go(v, seen),
                None => e.clone(),
            },
            Kind::Sort(l) => Expr::sort(self.inst_level(l)),
            Kind::Const(n, ls) => {
                Expr::cnst(n.clone(), ls.iter().map(|l| self.inst_level(l)).collect())
            }
            Kind::App(..) => {
                let (h, args) = e.unfold_apps();
                let args: Vec<Expr> = args.iter().map(|a| self.inst_go(a, seen)).collect();
                let mut done = None;
                if let Kind::MVar(id) = h.kind() {
                    if let Some(v) = &self.mvars[*id as usize].val {
                        let v = self.inst_go(v, seen);
                        done = Some(beta(&v, &args));
                    }
                }
                match done {
                    Some(x) => x,
                    None => Expr::apps(self.inst_go(&h, seen), args),
                }
            }
            Kind::Lam(b, t, body) => {
                Expr::lam(b.clone(), self.inst_go(t, seen), self.inst_go(body, seen))
            }
            Kind::Pi(b, t, body) => {
                Expr::pi(b.clone(), self.inst_go(t, seen), self.inst_go(body, seen))
            }
            Kind::Let(n, t, v, body) => Expr::let_(
                n.clone(),
                self.inst_go(t, seen),
                self.inst_go(v, seen),
                self.inst_go(body, seen),
            ),
            Kind::Proj(s, i, x) => Expr::proj(s.clone(), *i, self.inst_go(x, seen)),
            _ => e.clone(),
        };
        if !leaf {
            seen.insert(e.clone(), r.clone());
        }
        r
    }

    /// The first unassigned metavariable in `e` (after instantiating).
    pub fn first_unassigned(&self, e: &Expr) -> Option<u64> {
        fn go(m: &Meta, e: &Expr, out: &mut Option<u64>) {
            if out.is_some() || !e.has_mvar() {
                return;
            }
            match e.kind() {
                Kind::MVar(id) => {
                    if m.mvars[*id as usize].val.is_none() {
                        *out = Some(*id)
                    }
                }
                Kind::App(f, a) => {
                    go(m, f, out);
                    go(m, a, out)
                }
                Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => {
                    go(m, t, out);
                    go(m, b, out)
                }
                Kind::Let(_, t, v, b) => {
                    go(m, t, out);
                    go(m, v, out);
                    go(m, b, out)
                }
                Kind::Proj(_, _, x) => go(m, x, out),
                _ => {}
            }
        }
        let mut out = None;
        go(self, e, &mut out);
        out
    }

    /// Level metavariables left in `e`.
    pub fn level_mvars(&self, e: &Expr, out: &mut Vec<u64>) {
        fn lv(m: &Meta, l: &Level, out: &mut Vec<u64>) {
            match l {
                Level::MVar(id) => match &m.lmvars[*id as usize] {
                    Some(v) => lv(m, v, out),
                    None => {
                        if !out.contains(id) {
                            out.push(*id)
                        }
                    }
                },
                Level::Succ(a) => lv(m, a, out),
                Level::Max(a, b) | Level::IMax(a, b) => {
                    lv(m, a, out);
                    lv(m, b, out)
                }
                _ => {}
            }
        }
        if !e.has_mvar() {
            return;
        }
        match e.kind() {
            Kind::Sort(l) => lv(self, l, out),
            Kind::Const(_, ls) => ls.iter().for_each(|l| lv(self, l, out)),
            Kind::App(f, a) => {
                self.level_mvars(f, out);
                self.level_mvars(a, out)
            }
            Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => {
                self.level_mvars(t, out);
                self.level_mvars(b, out)
            }
            Kind::Let(_, t, v, b) => {
                self.level_mvars(t, out);
                self.level_mvars(v, out);
                self.level_mvars(b, out)
            }
            Kind::Proj(_, _, x) => self.level_mvars(x, out),
            _ => {}
        }
    }

    pub fn set_level(&mut self, id: u64, l: Level) {
        self.assign_level(id, l);
    }

    // ---- types ------------------------------------------------------------

    pub fn const_type(&self, n: &Name, ls: &[Level]) -> MResult<Expr> {
        let d = self
            .env
            .get(n)
            .ok_or_else(|| format!("unknown constant `{n}`"))?;
        if d.lparams.len() != ls.len() {
            return Err(format!(
                "`{n}` takes {} universe arguments, given {}",
                d.lparams.len(),
                ls.len()
            ));
        }
        Ok(d.ty.instantiate_levels(&d.lparams, ls))
    }

    /// The type of a well-typed term (no checking).
    pub fn infer(&mut self, e: &Expr) -> MResult<Expr> {
        self.tick()?;
        Ok(match e.kind() {
            Kind::BVar(_) => return Err("internal: loose bound variable".into()),
            Kind::FVar(id) => self.locals[id].ty.clone(),
            Kind::MVar(id) => self.mvars[*id as usize].ty.clone(),
            Kind::Sort(l) => Expr::sort(Level::succ(l.clone())),
            Kind::Const(n, ls) => self.const_type(n, ls)?,
            Kind::Nat(_) => Expr::cnst(names::NAT.into(), vec![]),
            Kind::App(..) => {
                let (f, args) = e.unfold_apps();
                let mut ft = self.infer(&f)?;
                let mut done = 0;
                for i in 0..args.len() {
                    if !matches!(ft.kind(), Kind::Pi(..)) {
                        ft = ft.instantiate(&args[done..i]);
                        done = i;
                        ft = self.whnf(&ft)?;
                    }
                    match ft.kind() {
                        Kind::Pi(_, _, b) => ft = b.clone(),
                        _ => {
                            return Err(format!(
                                "internal: not a function type: {}",
                                self.show(&ft)
                            ))
                        }
                    }
                }
                ft.instantiate(&args[done..])
            }
            Kind::Lam(..) => {
                let mut xs = Vec::new();
                let mut cur = e.clone();
                while let Kind::Lam(b, t, body) = cur.kind() {
                    let t = t.instantiate(&xs);
                    let x = self.push_local_m(&b.name, t, None, b.info, b.mult);
                    xs.push(x);
                    cur = body.clone();
                }
                let body = cur.instantiate(&xs);
                let bt = self.infer(&body)?;
                let r = self.mk_pi(&xs, bt);
                self.pop_locals(xs.len());
                r
            }
            Kind::Pi(..) => {
                let mut xs = Vec::new();
                let mut levels = Vec::new();
                let mut cur = e.clone();
                while let Kind::Pi(b, t, body) = cur.kind() {
                    let t = t.instantiate(&xs);
                    levels.push(self.sort_level(&t)?);
                    let x = self.push_local_m(&b.name, t, None, b.info, b.mult);
                    xs.push(x);
                    cur = body.clone();
                }
                let body = cur.instantiate(&xs);
                let mut l = self.sort_level(&body)?;
                for a in levels.into_iter().rev() {
                    l = Level::imax(a, l);
                }
                self.pop_locals(xs.len());
                Expr::sort(l)
            }
            Kind::Let(_, _, v, body) => {
                let b = body.instantiate1(v);
                self.infer(&b)?
            }
            Kind::Proj(s, i, x) => self.infer_proj(s, *i, x)?,
        })
    }

    /// Whether every application in `e` that mentions local `id` gives each
    /// argument the type its function expects. `infer` does not check
    /// arguments; a `rw` motive `fun z => P (mk z h)` with `h : z' < 5`
    /// passes `infer` but not this. Subterms without `id` are taken as
    /// already checked. Assignments made while comparing are undone.
    pub fn type_correct_at(&mut self, e: &Expr, id: u64) -> MResult<bool> {
        let m = self.mark();
        let r = self.tc_at(e, id);
        self.rollback(m);
        r
    }

    fn tc_at(&mut self, e: &Expr, id: u64) -> MResult<bool> {
        if !e.mentions_fvar(id) {
            return Ok(true);
        }
        match e.kind() {
            Kind::App(..) => {
                let (f, args) = e.unfold_apps();
                if !self.tc_at(&f, id)? {
                    return Ok(false);
                }
                for a in &args {
                    if !self.tc_at(a, id)? {
                        return Ok(false);
                    }
                }
                let mut ft = self.infer(&f)?;
                for a in &args {
                    ft = self.whnf(&ft)?;
                    let Kind::Pi(_, dom, body) = ft.kind() else {
                        return Ok(false);
                    };
                    let (dom, body) = (dom.clone(), body.clone());
                    let at = self.infer(a)?;
                    if !self.is_def_eq(&at, &dom)? {
                        return Ok(false);
                    }
                    ft = body.instantiate1(a);
                }
                Ok(true)
            }
            Kind::Lam(b, t, body) | Kind::Pi(b, t, body) => {
                if !self.tc_at(t, id)? {
                    return Ok(false);
                }
                let x = self.push_local_m(&b.name, t.clone(), None, b.info, b.mult);
                let r = self.tc_at(&body.instantiate1(&x), id);
                self.pop_locals(1);
                r
            }
            Kind::Let(_, t, v, body) => Ok(self.tc_at(t, id)?
                && self.tc_at(v, id)?
                && self.tc_at(&body.instantiate1(v), id)?),
            Kind::Proj(_, _, x) => self.tc_at(x, id),
            _ => Ok(true),
        }
    }

    pub fn pop_locals(&mut self, n: usize) {
        let k = self.live.len() - n;
        self.live.truncate(k);
    }

    /// The universe of a type.
    pub fn sort_level(&mut self, t: &Expr) -> MResult<Level> {
        let tt = self.infer(t)?;
        let tt = self.whnf(&tt)?;
        match tt.kind() {
            Kind::Sort(l) => Ok(self.inst_level(l)),
            _ => {
                // An unknown type: make it a sort.
                if let Kind::MVar(_) = self.instantiate(&tt).head().kind() {
                    let l = self.new_level_mvar();
                    if self.is_def_eq(&tt, &Expr::sort(l.clone()))? {
                        return Ok(l);
                    }
                }
                Err(format!(
                    "type expected, but `{}` has type `{}`",
                    self.show(t),
                    self.show(&tt)
                ))
            }
        }
    }

    pub fn is_prop(&mut self, ty: &Expr) -> MResult<bool> {
        let s = self.infer(ty)?;
        let s = self.whnf(&s)?;
        Ok(matches!(s.kind(), Kind::Sort(l) if self.inst_level(l).is_zero()))
    }

    pub fn is_proof(&mut self, e: &Expr) -> MResult<bool> {
        if matches!(e.kind(), Kind::Sort(_) | Kind::Pi(..)) {
            return Ok(false);
        }
        let t = self.infer(e)?;
        self.is_prop(&t)
    }

    // ---- reduction ----------------------------------------------------------

    fn can_unfold(&self, n: &Name) -> Option<(Expr, Vec<Name>)> {
        let d = self.env.get(n)?;
        match &d.kind {
            DeclKind::Def {
                transparency: Transparency::Sealed,
                ..
            } => None,
            DeclKind::Def {
                value,
                transparency,
                ..
            } => {
                if self.reducible_only && d.builtin {
                    // The prelude's `Nat` arithmetic computes on literals:
                    // not at reducible transparency.
                    None
                } else if *transparency == Transparency::Abbrev {
                    Some((value.clone(), d.lparams.clone()))
                } else if self.reducible_only {
                    None
                } else if self.unfold.contains(n) {
                    Some((value.clone(), d.lparams.clone()))
                } else if self.unfold_all {
                    let mut log = self.unfold_log.borrow_mut();
                    if !log.contains(n) {
                        log.push(n.clone());
                    }
                    Some((value.clone(), d.lparams.clone()))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Unfolds the head constant once, if allowed.
    pub fn unfold_head(&self, e: &Expr) -> Option<Expr> {
        let (h, args) = e.unfold_apps();
        if let Kind::Const(n, ls) = h.kind() {
            let (v, ps) = self.can_unfold(n)?;
            if ps.len() != ls.len() {
                return None;
            }
            if ps.is_empty() {
                return Some(beta(&v, &args));
            }
            let cached = self.inst_values.borrow().get(&h).cloned();
            let v = match cached {
                Some(v) => v,
                None => {
                    let v = v.instantiate_levels(&ps, ls);
                    self.inst_values.borrow_mut().insert(h.clone(), v.clone());
                    v
                }
            };
            return Some(beta(&v, &args));
        }
        None
    }

    /// Beta, zeta, let-locals, assigned metavariables and iota.
    pub fn whnf_core(&mut self, e: &Expr) -> MResult<Expr> {
        let mut e = e.clone();
        loop {
            self.tick()?;
            match e.kind() {
                Kind::MVar(id) => match &self.mvars[*id as usize].val {
                    Some(v) => e = v.clone(),
                    None => return Ok(e),
                },
                Kind::FVar(id) => match &self.locals[id].val {
                    Some(v) if !self.opaque.contains(id) => e = v.clone(),
                    _ => return Ok(e),
                },
                Kind::Let(_, _, v, b) => e = b.instantiate1(v),
                Kind::Proj(s, i, x) => match self.reduce_proj(s, *i, x)? {
                    Some(r) => e = r,
                    None => return Ok(e),
                },
                Kind::App(..) => {
                    let (h, args) = e.unfold_apps();
                    match h.kind() {
                        Kind::Lam(..) => e = beta(&h, &args),
                        Kind::MVar(id) if self.mvars[*id as usize].val.is_some() => {
                            let v = self.mvars[*id as usize].val.clone().unwrap();
                            e = beta(&v, &args)
                        }
                        Kind::FVar(id)
                            if self.locals[id].val.is_some() && !self.opaque.contains(id) =>
                        {
                            let v = self.locals[id].val.clone().unwrap();
                            e = beta(&v, &args)
                        }
                        Kind::Let(_, _, v, b) => e = Expr::apps(b.instantiate1(v), args),
                        // A projection applied to arguments: `(proj S i x) a`.
                        Kind::Proj(s, i, x) => match self.reduce_proj(s, *i, x)? {
                            Some(r) => e = Expr::apps(r, args),
                            None => return Ok(e),
                        },
                        Kind::Const(n, ls) => match self.reduce_rec(n, ls, &args)? {
                            Some(r) => e = r,
                            None => match self.reduce_quot(n, &args)? {
                                Some(r) => e = r,
                                None => return Ok(e),
                            },
                        },
                        _ => return Ok(e),
                    }
                }
                _ => return Ok(e),
            }
        }
    }

    /// `Quot.lift f h (Quot.mk r a) ↦ f a` and `Quot.ind p (Quot.mk r a) ↦ p a`.
    /// The structure-like type `s`: (parameters, constructor).
    fn structure_like(&self, s: &str) -> Option<(usize, Name)> {
        match &self.env.get(s)?.kind {
            DeclKind::Inductive {
                all,
                nparams,
                nindices,
                ctors,
                is_rec,
            } if all.len() == 1 && *nindices == 0 && ctors.len() == 1 && !*is_rec => {
                Some((*nparams, ctors[0].clone()))
            }
            _ => None,
        }
    }

    /// The type of `proj s i x` (as the kernel computes it, unchecked).
    fn infer_proj(&mut self, s: &Name, i: u32, x: &Expr) -> MResult<Expr> {
        let Some((nparams, ctor)) = self.structure_like(s) else {
            return Err(format!("projection from `{s}`, which is not a structure"));
        };
        let xt = self.infer(x)?;
        let xt = self.whnf(&xt)?;
        let (h, params) = xt.unfold_apps();
        let Kind::Const(_, ls) = h.kind() else {
            return Err("projection of a term whose type is not a structure".into());
        };
        let ls = ls.clone();
        let mut ty = self.const_type(&ctor, &ls)?;
        for p in params.iter().take(nparams) {
            ty = self.whnf(&ty)?;
            let Kind::Pi(_, _, b) = ty.kind() else {
                return Err("constructor type has too few parameters".into());
            };
            ty = b.instantiate1(p);
        }
        for j in 0..i {
            ty = self.whnf(&ty)?;
            let Kind::Pi(_, _, b) = ty.kind() else {
                return Err(format!("`{s}` has no field {i}"));
            };
            ty = b.instantiate1(&Expr::proj(s.clone(), j, x.clone()));
        }
        ty = self.whnf(&ty)?;
        match ty.kind() {
            Kind::Pi(_, d, _) => Ok(d.clone()),
            _ => Err(format!("`{s}` has no field {i}")),
        }
    }

    /// `proj s i (S.mk ps fs) ↦ fs[i]`.
    fn reduce_proj(&mut self, s: &Name, i: u32, x: &Expr) -> MResult<Option<Expr>> {
        let Some((nparams, ctor)) = self.structure_like(s) else {
            return Ok(None);
        };
        let xw = self.whnf(x)?;
        let (h, args) = xw.unfold_apps();
        match h.const_name() {
            Some(n) if *n == ctor && args.len() > nparams + i as usize => {
                Ok(Some(args[nparams + i as usize].clone()))
            }
            _ => Ok(None),
        }
    }

    fn reduce_quot(&mut self, n: &Name, args: &[Expr]) -> MResult<Option<Expr>> {
        let (major, fun) = match &**n {
            "Quot.lift" => (5, 3),
            "Quot.ind" => (4, 3),
            _ => return Ok(None),
        };
        if args.len() <= major || !matches!(self.env.get(n).map(|d| &d.kind), Some(DeclKind::Quot))
        {
            return Ok(None);
        }
        let q = self.whnf(&args[major])?;
        let (qh, qargs) = q.unfold_apps();
        if qh.const_name().map(|c| &**c) != Some("Quot.mk") || qargs.len() != 3 {
            return Ok(None);
        }
        let r = Expr::app(args[fun].clone(), qargs[2].clone());
        Ok(Some(Expr::apps(r, args[major + 1..].iter().cloned())))
    }

    fn reduce_rec(&mut self, n: &Name, ls: &[Level], args: &[Expr]) -> MResult<Option<Expr>> {
        let Some(d) = self.env.get(n) else {
            return Ok(None);
        };
        let DeclKind::Rec {
            nparams,
            nindices,
            nmotives,
            nminors,
            rules,
            ..
        } = &d.kind
        else {
            return Ok(None);
        };
        let major_idx = nparams + nmotives + nminors + nindices;
        if args.len() <= major_idx {
            return Ok(None);
        }
        let major = self.whnf(&args[major_idx])?;
        let mut major = nat_lit_to_ctor(&major);
        if let DeclKind::Rec { all, .. } = &d.kind {
            if lee_core::tc::is_k_like(self.env, all, rules, *nmotives)
                && major.head().const_name() != Some(&rules[0].ctor)
            {
                let (all0, ctor, np) = (all[0].clone(), rules[0].ctor.clone(), *nparams);
                if let Some(c) = self.k_ctor(&major, &all0, &ctor, np)? {
                    major = c;
                }
            }
        }
        let (mh, margs) = major.unfold_apps();
        let Kind::Const(cn, _) = mh.kind() else {
            return Ok(None);
        };
        let Some(rule) = rules.iter().find(|r| &r.ctor == cn) else {
            return Ok(None);
        };
        if margs.len() < rule.nfields {
            return Ok(None);
        }
        let rhs = rule.rhs.instantiate_levels(&d.lparams, ls);
        let mut all: Vec<Expr> = args[..nparams + nmotives + nminors].to_vec();
        all.extend_from_slice(&margs[margs.len() - rule.nfields..]);
        let r = beta(&rhs, &all);
        Ok(Some(Expr::apps(r, args[major_idx + 1..].iter().cloned())))
    }

    /// K-like reduction (see the kernel's `k_ctor`).
    fn k_ctor(
        &mut self,
        major: &Expr,
        ind: &Name,
        ctor: &Name,
        nparams: usize,
    ) -> MResult<Option<Expr>> {
        let mty = self.infer(major)?;
        let mty = self.whnf(&mty)?;
        let (th, targs) = mty.unfold_apps();
        let Kind::Const(tn, tls) = th.kind() else {
            return Ok(None);
        };
        if tn != ind || targs.len() < nparams {
            return Ok(None);
        }
        let c = Expr::apps(
            Expr::cnst(ctor.clone(), tls.to_vec()),
            targs[..nparams].iter().cloned(),
        );
        let cty = self.infer(&c)?;
        if self.is_def_eq(&cty, &mty)? {
            Ok(Some(c))
        } else {
            Ok(None)
        }
    }

    /// Native arithmetic on literals for the prelude's operations.
    fn reduce_nat(&mut self, e: &Expr) -> MResult<Option<Expr>> {
        let (h, args) = e.unfold_apps();
        let Kind::Const(n, _) = h.kind() else {
            return Ok(None);
        };
        if args.len() != 2 || !names::NAT_BINOPS.contains(&&**n) {
            return Ok(None);
        }
        if !self.env.get(n).map(|d| d.builtin).unwrap_or(false) {
            return Ok(None);
        }
        // Arithmetic arguments last: if the other is no literal, they need
        // not be normalized (`x * k + a` would evaluate `x * k` one
        // addition at a time, as deep as `k`).
        let arith = |e: &Expr| {
            e.head()
                .const_name()
                .is_some_and(|n| names::NAT_BINOPS.contains(&&**n) || &**n == "Nat.rec")
        };
        let order = if arith(&args[0]) && !arith(&args[1]) {
            [1, 0]
        } else {
            [0, 1]
        };
        let mut lits = [BigNat::zero(), BigNat::zero()];
        for i in order {
            let w = self.whnf(&args[i])?;
            let Some(v) = lit_of(&w) else {
                return Ok(None);
            };
            lits[i] = v;
        }
        let [a, b] = lits;
        Ok(lee_core::tc::nat_binop(n, &a, &b))
    }

    pub fn whnf(&mut self, e: &Expr) -> MResult<Expr> {
        // Nested evaluation (a recursive function on a large argument) is
        // reported instead of overflowing the stack.
        if self.whnf_depth >= 20_000 {
            return Err("evaluation nests too deeply (more than 20000 levels)".into());
        }
        // `unfold_all` logs what it unfolds: not cached.
        let cache = !self.unfold_all
            && !self.reducible_only
            && !e.has_mvar()
            && !matches!(e.kind(), Kind::Sort(_) | Kind::Pi(..) | Kind::Lam(..));
        if cache {
            if self.whnf_cache_for.0 != self.unfold || self.whnf_cache_for.1 != self.opaque.len() {
                self.whnf_cache.clear();
                self.whnf_cache_for = (self.unfold.clone(), self.opaque.len());
            }
            if let Some(r) = self.whnf_cache.get(e) {
                return Ok(r.clone());
            }
        }
        self.whnf_depth += 1;
        let r = self.whnf_go(e);
        self.whnf_depth -= 1;
        if cache {
            if let Ok(v) = &r {
                if !v.has_mvar() {
                    if self.whnf_cache.len() > 200_000 {
                        self.whnf_cache.clear();
                    }
                    self.whnf_cache.insert(e.clone(), v.clone());
                }
            }
        }
        r
    }

    fn whnf_go(&mut self, e: &Expr) -> MResult<Expr> {
        let mut e = self.whnf_core(e)?;
        loop {
            if self.reducible_only {
                match self.unfold_head(&e) {
                    Some(u) => {
                        e = self.whnf_core(&u)?;
                        continue;
                    }
                    None => return Ok(e),
                }
            }
            if let Some(r) = self.reduce_nat(&e)? {
                return Ok(r);
            }
            if self.big_nat_op(&e) {
                return Ok(e);
            }
            match self.unfold_head(&e) {
                Some(u) => e = self.whnf_core(&u)?,
                None => return Ok(e),
            }
        }
    }

    // ---- unification ----------------------------------------------------------

    pub fn level_eq(&mut self, a: &Level, b: &Level) -> bool {
        let a = simp_level(&self.inst_level(a));
        let b = simp_level(&self.inst_level(b));
        if a == b {
            return true;
        }
        if !a.has_mvar() && !b.has_mvar() {
            return a.equiv(&b);
        }
        match (&a, &b) {
            (Level::MVar(i), _) if !level_occurs(*i, &b) => {
                self.assign_level(*i, b.clone());
                true
            }
            (_, Level::MVar(i)) if !level_occurs(*i, &a) => {
                self.assign_level(*i, a.clone());
                true
            }
            (Level::Succ(x), Level::Succ(y)) => self.level_eq(x, y),
            (Level::Zero, Level::Succ(_)) | (Level::Succ(_), Level::Zero) => false,
            (Level::Max(a1, a2), Level::Max(b1, b2)) => {
                let m = self.mark();
                if self.level_eq(a1, b1) && self.level_eq(a2, b2) {
                    return true;
                }
                self.rollback(m);
                self.lpostponed.push((a.clone(), b.clone()));
                true
            }
            _ => {
                if std::env::var("LEE_DEBUG").is_ok() {
                    eprintln!("level postponed: {a} =?= {b}");
                }
                self.lpostponed.push((a.clone(), b.clone()));
                true
            }
        }
    }

    pub fn is_def_eq(&mut self, a: &Expr, b: &Expr) -> MResult<bool> {
        let r = self.is_def_eq_impl(a, b)?;
        if !r && std::env::var("LEE_DEBUG").is_ok() {
            eprintln!("defeq failed: {}  =?=  {}", self.show(a), self.show(b));
        }
        Ok(r)
    }

    fn is_def_eq_impl(&mut self, a: &Expr, b: &Expr) -> MResult<bool> {
        self.tick()?;
        if a == b {
            return Ok(true);
        }
        let a = self.instantiate(a);
        let b = self.instantiate(b);
        if a == b {
            return Ok(true);
        }
        match (a.kind(), b.kind()) {
            (Kind::Sort(x), Kind::Sort(y)) => return Ok(self.level_eq(x, y)),
            (Kind::Nat(x), Kind::Nat(y)) => return Ok(x == y),
            _ => {}
        }
        // Without holes the answer depends only on the terms and on what may
        // unfold; not while unfolding is logged (`unfold_all` records the
        // names a proof needs, which a remembered answer would skip).
        if !self.unfold_all && !a.has_mvar() && !b.has_mvar() {
            let key = (a.clone(), b.clone(), self.defeq_settings());
            if let Some(r) = self.defeq_cache.get(&key) {
                return Ok(*r);
            }
            let r = self.is_def_eq_core(&a, &b)?;
            self.defeq_cache.insert(key, r);
            return Ok(r);
        }
        self.is_def_eq_core(&a, &b)
    }

    /// What `is_def_eq` may unfold, as a key for its cache.
    fn defeq_settings(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut h = lee_core::fxhash::FxHasher::default();
        (self.approx, self.reducible_only).hash(&mut h);
        self.unfold.hash(&mut h);
        let mut op: Vec<u64> = self.opaque.iter().copied().collect();
        op.sort_unstable();
        op.hash(&mut h);
        h.finish()
    }

    fn is_def_eq_core(&mut self, a: &Expr, b: &Expr) -> MResult<bool> {
        let (a, b) = (a.clone(), b.clone());
        // Flexible terms.
        let af = is_flex(&a);
        let bf = is_flex(&b);
        if af || bf {
            if af && bf {
                let (ha, aa) = a.unfold_apps();
                let (hb, ba) = b.unfold_apps();
                if ha == hb && aa.len() == ba.len() {
                    let m = self.mark();
                    if self.args_eq(&aa, &ba)? {
                        return Ok(true);
                    }
                    self.rollback(m);
                }
            }
            let mut failed = false;
            if af {
                let m = self.mark();
                match self.assign_pattern(&a, &b)? {
                    Some(true) => return Ok(true),
                    Some(false) => {
                        self.rollback(m);
                        failed = true;
                    }
                    None => {}
                }
            }
            if bf {
                let m = self.mark();
                match self.assign_pattern(&b, &a)? {
                    Some(true) => return Ok(true),
                    Some(false) => {
                        self.rollback(m);
                        failed = true;
                    }
                    None => {}
                }
            }
            if failed {
                return Ok(false);
            }
            // Not a pattern: unfold the other side if that helps, else wait.
            let a2 = self.whnf_core(&a)?;
            let b2 = self.whnf_core(&b)?;
            if a2 != a || b2 != b {
                return self.is_def_eq(&a2, &b2);
            }
            // First-order approximation: `?m a =?= f b` by `?m =?= f`, `a =?= b`.
            if self.approx {
                let (flex, rigid) = if af { (&a, &b) } else { (&b, &a) };
                if let (Kind::App(f1, x1), Kind::App(f2, x2)) = (flex.kind(), rigid.kind()) {
                    {
                        let m = self.mark();
                        if self.is_def_eq(f1, f2)? && self.is_def_eq(x1, x2)? {
                            return Ok(true);
                        }
                        self.rollback(m);
                    }
                }
            }
            self.postponed.push((a, b));
            return Ok(true);
        }
        // Binders.
        if let (Kind::Lam(_, t1, b1), Kind::Lam(_, t2, b2))
        | (Kind::Pi(_, t1, b1), Kind::Pi(_, t2, b2)) = (a.kind(), b.kind())
        {
            let same_kind = matches!(
                (a.kind(), b.kind()),
                (Kind::Lam(..), Kind::Lam(..)) | (Kind::Pi(..), Kind::Pi(..))
            );
            if same_kind {
                if let (Kind::Pi(ba, ..), Kind::Pi(bb, ..)) = (a.kind(), b.kind()) {
                    if ba.mult != bb.mult {
                        return Ok(false);
                    }
                }
                if !self.is_def_eq(t1, t2)? {
                    return Ok(false);
                }
                let name = binder_name(&a);
                let x = self.push_local(&name, t1.clone(), None, BinderInfo::Default);
                let r = self.is_def_eq(&b1.instantiate1(&x), &b2.instantiate1(&x));
                self.pop_locals(1);
                return r;
            }
        }
        if let Some(r) = self.offset_def_eq(&a, &b)? {
            return Ok(r);
        }
        // A numeral whose instance is still a hole against a literal
        // (`show 5 < 10`, where `5 : ?α` met the goal's `5 : Nat`).
        if let Some(r) = self.numeral_vs_lit(&a, &b)? {
            return Ok(r);
        }
        if let Some(r) = self.numeral_vs_lit(&b, &a)? {
            return Ok(r);
        }
        // Weak head normal forms without delta.
        let a2 = self.whnf_core(&a)?;
        let b2 = self.whnf_core(&b)?;
        if a2 != a || b2 != b {
            return self.is_def_eq(&a2, &b2);
        }
        // Proof irrelevance.
        if self.is_proof(&a)? {
            let ta = self.infer(&a)?;
            let tb = self.infer(&b)?;
            if self.is_def_eq(&ta, &tb)? {
                return Ok(true);
            }
        }
        let m = self.mark();
        if self.lazy_delta(a.clone(), b.clone())? {
            return Ok(true);
        }
        self.rollback(m);
        // Structure eta, as the kernel: `(e.1, e.2) =?= e` (leemath #15).
        Ok(self.eta_struct(&a, &b)? || self.eta_struct(&b, &a)?)
    }

    /// `c` a structure's constructor applied to all its fields, against `e`:
    /// each field against the projection of `e`.
    fn eta_struct(&mut self, e: &Expr, c: &Expr) -> MResult<bool> {
        let (h, args) = c.unfold_apps();
        let Kind::Const(cn, ls) = h.kind() else {
            return Ok(false);
        };
        let Some(cd) = self.env.get(cn) else {
            return Ok(false);
        };
        let DeclKind::Ctor {
            induct,
            nparams,
            nfields,
            ..
        } = &cd.kind
        else {
            return Ok(false);
        };
        let (induct, nparams, nfields) = (induct.clone(), *nparams, *nfields);
        if self.structure_like(&induct).is_none() || args.len() != nparams + nfields {
            return Ok(false);
        }
        // The fields' names, for the projection functions (`Prod.fst`).
        let mut names = Vec::new();
        let mut t = cd.ty.clone();
        while let Kind::Pi(b, _, body) = t.kind() {
            names.push(b.name.clone());
            t = body.clone();
        }
        let ls = ls.clone();
        // Two constructor applications are compared argument by argument.
        if let Kind::Const(en, _) = e.head().kind() {
            if matches!(
                self.env.get(en).map(|d| &d.kind),
                Some(DeclKind::Ctor { .. })
            ) {
                return Ok(false);
            }
        }
        let m = self.mark();
        let (te, tc) = (self.infer(e)?, self.infer(c)?);
        if !self.is_def_eq(&te, &tc)? {
            self.rollback(m);
            return Ok(false);
        }
        for k in 0..nfields {
            let p = Expr::proj(induct.clone(), k as u32, e.clone());
            let mk = self.mark();
            if self.is_def_eq(&p, &args[nparams + k])? {
                continue;
            }
            self.rollback(mk);
            // `Prod.fst e`: a projection function defined by `casesOn`.
            let pf = names
                .get(nparams + k)
                .map(|n| format!("{induct}.{n}"))
                .filter(|n| self.env.get(n).is_some());
            let ok = match pf {
                Some(n) => {
                    let f = Expr::apps(
                        Expr::cnst(n.as_str().into(), ls.to_vec()),
                        args[..nparams]
                            .iter()
                            .cloned()
                            .chain(std::iter::once(e.clone())),
                    );
                    self.is_def_eq(&f, &args[nparams + k])?
                }
                None => false,
            };
            if !ok {
                self.rollback(m);
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn nat_add(&self) -> bool {
        self.env.get("Nat.add").is_some_and(|d| d.builtin)
    }

    /// `e` as `base + k`, every offset peeled off in a loop (see
    /// `nat_offset`), `base` in weak head normal form; a literal base is
    /// folded into `k` and becomes `0`.
    fn peel(&mut self, e: &Expr) -> MResult<(Expr, BigNat)> {
        let na = self.nat_add();
        let mut acc = BigNat::zero();
        let mut e = e.clone();
        loop {
            self.tick()?;
            if let Some((b, k)) = nat_offset(&e, na) {
                acc = acc.add(&k);
                e = b;
                continue;
            }
            let w = self.whnf(&e)?;
            if let Some((b, k)) = nat_offset(&w, na) {
                acc = acc.add(&k);
                e = b;
                continue;
            }
            return Ok(match lit_of(&w) {
                Some(n) => (Expr::nat(BigNat::zero()), acc.add(&n)),
                None => (w, acc),
            });
        }
    }

    /// `a =?= b` when either is an offset `x + k`: peel both and cancel,
    /// rather than unfolding one `succ` per step.
    fn offset_def_eq(&mut self, a: &Expr, b: &Expr) -> MResult<Option<bool>> {
        let na = self.nat_add();
        if nat_offset(a, na).is_none() && nat_offset(b, na).is_none() {
            return Ok(None);
        }
        let (x, j) = self.peel(a)?;
        let (y, k) = self.peel(b)?;
        if j == k {
            return Ok(Some(self.is_def_eq(&x, &y)?));
        }
        let (x, d, y) = if j > k {
            (x, j.sub(&k), y)
        } else {
            (y, k.sub(&j), x)
        };
        // `x + d =?= y` with `d ≥ 1`: `y` is a normal form and no offset.
        let y = self.instantiate(&y);
        if is_flex(&y) && na {
            let lhs = if matches!(x.kind(), Kind::Nat(z) if z.is_zero()) {
                Expr::nat(d)
            } else {
                Expr::apps(Expr::cnst("Nat.add".into(), vec![]), [x, Expr::nat(d)])
            };
            return Ok(Some(self.is_def_eq(&lhs, &y)?));
        }
        if y.has_mvar() {
            // it may still reduce to a `succ` once its holes are filled
            return Ok(None);
        }
        // `x + d` reduces to a `succ`; `y` is zero or stuck.
        Ok(Some(false))
    }

    /// `OfNat.ofNat T n ?h =?= m` for a literal `m`: the type must be
    /// `Nat`, and the instance is then Nat's own.
    fn numeral_vs_lit(&mut self, a: &Expr, b: &Expr) -> MResult<Option<bool>> {
        let (h, args) = a.unfold_apps();
        if h.const_name().map(|n| &**n) != Some("OfNat.ofNat") || args.len() != 3 {
            return Ok(None);
        }
        let inst = self.instantiate(&args[2]);
        if !is_flex(&inst) || self.env.get("instOfNatNat").is_none() {
            return Ok(None);
        }
        let b = self.whnf(b)?;
        let Kind::Nat(m) = b.kind() else {
            return Ok(None);
        };
        let Kind::Nat(n) = args[1].kind() else {
            return Ok(None);
        };
        if n != m {
            return Ok(Some(false));
        }
        let nat = Expr::cnst("Nat".into(), vec![]);
        let mk = self.mark();
        let v = Expr::app(Expr::cnst("instOfNatNat".into(), vec![]), args[1].clone());
        if self.is_def_eq(&args[0], &nat)? && self.is_def_eq(&inst, &v)? {
            return Ok(Some(true));
        }
        self.rollback(mk);
        Ok(None)
    }

    /// `x` and `y` are certainly different: two different literals, or a
    /// literal and a local with no value.
    fn clearly_ne(&self, x: &Expr, y: &Expr) -> bool {
        let x = self.instantiate(x);
        let y = self.instantiate(y);
        let opaque = |e: &Expr| match e.kind() {
            Kind::FVar(id) => self.locals.get(id).is_some_and(|l| l.val.is_none()),
            _ => false,
        };
        match (x.kind(), y.kind()) {
            (Kind::Nat(a), Kind::Nat(b)) => a != b,
            (Kind::Nat(_), _) => opaque(&y),
            (_, Kind::Nat(_)) => opaque(&x),
            _ => false,
        }
    }

    fn args_eq(&mut self, xs: &[Expr], ys: &[Expr]) -> MResult<bool> {
        // A cheap mismatch first, so as not to compare costly arguments
        // (`a * k + a` against `a * k + 0`).
        if xs.iter().zip(ys).any(|(x, y)| self.clearly_ne(x, y)) {
            return Ok(false);
        }
        for (x, y) in xs.iter().zip(ys) {
            if !self.is_def_eq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn height(&self, e: &Expr) -> Option<usize> {
        let n = e.head().const_name()?;
        self.can_unfold(n)?;
        self.env.position(n)
    }

    /// A builtin Nat operation on a large offset (over 2^24) such as `A + 2147483648`,
    /// not all literals (those are computed): unfolding it steps through
    /// the offset one `succ` at a time, so lazy delta leaves it folded.
    fn big_nat_op(&self, e: &Expr) -> bool {
        let (h, args) = e.unfold_apps();
        let Some(n) = h.const_name() else {
            return false;
        };
        if !n.starts_with("Nat.") || !self.env.get(n).is_some_and(|d| d.builtin) {
            return false;
        }
        fn big(e: &Expr) -> bool {
            match e.kind() {
                Kind::Nat(z) => z.bits() > 24,
                Kind::App(..) => {
                    let (h, args) = e.unfold_apps();
                    big(&h) || args.iter().any(big)
                }
                _ => false,
            }
        }
        !args.iter().all(|a| lit_of(a).is_some()) && args.iter().any(big)
    }

    fn lazy_delta(&mut self, mut a: Expr, mut b: Expr) -> MResult<bool> {
        loop {
            self.tick()?;
            // Same head constant: try the arguments first.
            let (ha, aa) = a.unfold_apps();
            let (hb, ba) = b.unfold_apps();
            if let (Kind::Const(n1, l1), Kind::Const(n2, l2)) = (ha.kind(), hb.kind()) {
                if n1 == n2 && aa.len() == ba.len() && l1.len() == l2.len() {
                    let m = self.mark();
                    let mut ok = true;
                    for (x, y) in l1.iter().zip(l2.iter()) {
                        if !self.level_eq(x, y) {
                            ok = false;
                            break;
                        }
                    }
                    if ok && self.args_eq(&aa, &ba)? {
                        return Ok(true);
                    }
                    self.rollback(m);
                }
            }
            if !self.reducible_only {
                if let Some(r) = self.reduce_nat(&a)? {
                    return self.is_def_eq(&r, &b);
                }
                if let Some(r) = self.reduce_nat(&b)? {
                    return self.is_def_eq(&a, &r);
                }
            }
            let da = self.height(&a).filter(|_| !self.big_nat_op(&a));
            let db = self.height(&b).filter(|_| !self.big_nat_op(&b));
            match (da, db) {
                (None, None) => break,
                (Some(x), Some(y)) if x == y => {
                    a = self.whnf_core(&self.unfold_head(&a).unwrap())?;
                    b = self.whnf_core(&self.unfold_head(&b).unwrap())?;
                }
                (Some(x), Some(y)) if x > y => {
                    a = self.whnf_core(&self.unfold_head(&a).unwrap())?
                }
                (Some(_), None) => a = self.whnf_core(&self.unfold_head(&a).unwrap())?,
                _ => b = self.whnf_core(&self.unfold_head(&b).unwrap())?,
            }
            if a == b {
                return Ok(true);
            }
            if is_flex(&a)
                || is_flex(&b)
                || !matches!(a.kind(), Kind::App(..) | Kind::Const(..))
                || !matches!(b.kind(), Kind::App(..) | Kind::Const(..))
            {
                return self.is_def_eq(&a, &b);
            }
        }
        self.structural(&a, &b)
    }

    fn structural(&mut self, a: &Expr, b: &Expr) -> MResult<bool> {
        match (a.kind(), b.kind()) {
            (Kind::Const(n1, l1), Kind::Const(n2, l2)) => {
                if n1 != n2 || l1.len() != l2.len() {
                    return Ok(false);
                }
                for (x, y) in l1.iter().zip(l2.iter()) {
                    if !self.level_eq(x, y) {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Kind::FVar(x), Kind::FVar(y)) => Ok(x == y),
            (Kind::Nat(_), _) | (_, Kind::Nat(_)) => {
                let a2 = nat_lit_to_ctor(a);
                let b2 = nat_lit_to_ctor(b);
                if a2 != *a || b2 != *b {
                    return self.is_def_eq(&a2, &b2);
                }
                Ok(false)
            }
            (Kind::App(..), Kind::App(..)) => {
                let (ha, aa) = a.unfold_apps();
                let (hb, ba) = b.unfold_apps();
                if aa.len() != ba.len() {
                    return self.eta(a, b);
                }
                let m = self.mark();
                if self.is_def_eq(&ha, &hb)? && self.args_eq(&aa, &ba)? {
                    return Ok(true);
                }
                self.rollback(m);
                self.eta(a, b)
            }
            _ => self.eta(a, b),
        }
    }

    /// `λ x, f x =?= f`
    fn eta(&mut self, a: &Expr, b: &Expr) -> MResult<bool> {
        let (lam, other) = match (a.kind(), b.kind()) {
            (Kind::Lam(..), _) => (a, b),
            (_, Kind::Lam(..)) => (b, a),
            _ => return Ok(false),
        };
        let Kind::Lam(bd, t, body) = lam.kind() else {
            unreachable!()
        };
        let x = self.push_local_m(&bd.name, t.clone(), None, bd.info, bd.mult);
        let r = self.is_def_eq(&body.instantiate1(&x), &Expr::app(other.clone(), x.clone()));
        self.pop_locals(1);
        r
    }

    /// `?m xs := t` when the arguments are distinct locals. `None` when it is
    /// not a pattern.
    fn assign_pattern(&mut self, flex: &Expr, t: &Expr) -> MResult<Option<bool>> {
        let (h, args) = flex.unfold_apps();
        let Kind::MVar(id) = h.kind() else {
            return Ok(None);
        };
        let mut ids = Vec::new();
        for a in &args {
            match a.kind() {
                Kind::FVar(x) if !ids.contains(x) => ids.push(*x),
                _ => return Ok(None),
            }
        }
        let mut t = self.instantiate(t);
        if mentions_mvar(&t, *id) {
            // `?m =?= f (?m)`: maybe after unfolding.
            let t2 = self.whnf(&t)?;
            if mentions_mvar(&t2, *id) {
                return Ok(Some(false));
            }
            t = t2;
        }
        // Locals not in the spine: unfold let-bound ones, else fail.
        let mut extra = Vec::new();
        collect_fvars(&t, &mut extra);
        extra.retain(|x| !ids.contains(x));
        if !extra.is_empty() {
            let lets: Vec<u64> = extra
                .iter()
                .copied()
                .filter(|x| self.locals[x].val.is_some())
                .collect();
            if lets.len() < extra.len() {
                // A spine with fewer locals than the term uses: try
                // reducing first.
                let mut t2 = self.whnf(&t)?;
                let mut extra2 = Vec::new();
                collect_fvars(&t2, &mut extra2);
                extra2.retain(|x| !ids.contains(x));
                // Still locals outside the spine. When the hole being solved
                // is a type (`?β xs : Type u`, not a proposition) and `t` holds holes applied to
                // those locals only because they were made in a larger
                // context (`Option (?a xs x✝)` for `none` in a loop body),
                // prune them to `?a' xs` when they cannot depend on the
                // locals, as Lean does (leeos #4). Only for type holes, and
                // not for `?m := ?m'`: pruning for terms changed which
                // solutions other problems found and made leeai's rstat
                // tests run out of steps (v2.44–v2.46).
                let is_type_hole = {
                    let fty = self.infer(flex).ok().map(|x| self.instantiate(&x));
                    matches!(fty.as_ref().map(|x| x.kind()), Some(Kind::Sort(l)) if !matches!(self.inst_level(l), Level::Zero))
                        && !matches!(t.unfold_apps().0.kind(), Kind::MVar(_))
                };
                if !extra2.is_empty() && t.has_mvar() && is_type_hole {
                    let drop: Vec<u64> = extra2
                        .iter()
                        .copied()
                        .filter(|x| self.locals.get(x).is_some_and(|d| d.val.is_none()))
                        .collect();
                    if drop.len() == extra2.len() {
                        let mark = self.mark();
                        self.prune(&t, &drop);
                        let tp = self.instantiate(&t);
                        let mut e3 = Vec::new();
                        collect_fvars(&tp, &mut e3);
                        e3.retain(|x| !ids.contains(x) && self.locals[x].val.is_none());
                        if e3.is_empty() {
                            t2 = self.zeta_fvars(&tp);
                            extra2.clear();
                        } else {
                            self.rollback(mark);
                        }
                    }
                }
                if extra2.is_empty() {
                    t = t2;
                } else {
                    if std::env::var("LEE_DEBUG").is_ok() {
                        let names: Vec<String> = extra2
                            .iter()
                            .map(|x| self.locals[x].name.to_string())
                            .collect();
                        eprintln!(
                            "assign: {} mentions {:?} outside the spine",
                            self.show(&t),
                            names
                        );
                    }
                    return Ok(Some(false));
                }
            } else {
                t = self.zeta_fvars(&t);
            }
        }
        // Also the solution's type could mention a local the spine lacks;
        // the kernel catches anything wrong.
        // Eta: `?m xs ys =?= g ys` (g not mentioning ys) gives `?m := fun xs => g`,
        // not `fun xs ys => g ys`.
        let t_full = t.clone();
        while let Some(&last) = ids.last() {
            let Kind::App(f, a) = t.kind() else { break };
            if !matches!(a.kind(), Kind::FVar(x) if *x == last) || f.mentions_fvar(last) {
                break;
            }
            t = f.clone();
            ids.pop();
        }
        let xs: Vec<Expr> = ids.iter().map(|x| Expr::fvar(*x)).collect();
        let val = {
            let mut r = t.abstract_fvars(&ids);
            for (i, x) in ids.iter().enumerate().rev() {
                let d = &self.locals[x];
                let b = Binder {
                    name: d.name.clone(),
                    mult: lee_core::expr::Mult::Many,
                    info: BinderInfo::Default,
                };
                r = Expr::lam(b, self.instantiate(&d.ty).abstract_fvars(&ids[..i]), r);
            }
            r
        };
        let _ = xs;
        if val.has_fvar() {
            if std::env::var("LEE_DEBUG").is_ok() {
                eprintln!("assign: value not closed: {}", self.show(&t));
            }
            return Ok(Some(false));
        }
        // Unfolding let-bound locals may have brought the hole back.
        if mentions_mvar(&self.instantiate(&val), *id) {
            return Ok(Some(false));
        }
        // The types must agree too (this is what fixes universe levels).
        let mut hty = self.mvars[*id as usize].ty.clone();
        let mut ok_shape = true;
        for a in &args {
            match hty.kind() {
                Kind::Pi(_, _, b) => hty = b.instantiate1(a),
                _ => {
                    ok_shape = false;
                    break;
                }
            }
        }
        self.assign(*id, val);
        if ok_shape {
            let tty = self.infer(&t_full)?;
            if !self.is_def_eq(&tty, &hty)? {
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }

    /// Replaces let-bound locals by their values. The values are
    /// instantiated first: a raw value's holes carry the earlier locals in
    /// their spines, so substituting raw values again and again grew the
    /// term exponentially in a chain of lets (leeai #5: a `do` block with
    /// six `let`s and two `let mut`s took 26 s, now 0.24 s).
    fn zeta_fvars(&self, e: &Expr) -> Expr {
        let mut ids = Vec::new();
        collect_fvars(e, &mut ids);
        let lets: Vec<u64> = ids
            .into_iter()
            .filter(|x| self.locals[x].val.is_some())
            .collect();
        if lets.is_empty() {
            return e.clone();
        }
        let vals: Vec<Expr> = lets
            .iter()
            .map(|x| self.instantiate(self.locals[x].val.as_ref().unwrap()))
            .collect();
        let r = e.abstract_fvars(&lets).instantiate(&vals);
        self.zeta_fvars(&r)
    }

    /// Retries postponed problems; returns those still stuck.
    /// First-order approximation of the postponed problems `?m a… =?= g b…`
    /// (`?g (?f x) =?= g (f x)`: `?m a₁…aₙ₋ₖ =?= g` and `aᵢ =?= bᵢ` for the
    /// last `k`), each kept only if it succeeds. Whether any was solved.
    pub fn first_order_postponed(&mut self) -> MResult<bool> {
        let ps = std::mem::take(&mut self.postponed);
        let mut solved = false;
        for (a, b) in ps {
            let ai = self.instantiate(&a);
            let bi = self.instantiate(&b);
            let mut done = false;
            for (l, r) in [(&ai, &bi), (&bi, &ai)] {
                let (hl, xl) = l.unfold_apps();
                let (hr, xr) = r.unfold_apps();
                let flex =
                    matches!(hl.kind(), Kind::MVar(id) if self.mvars[*id as usize].val.is_none());
                if !flex
                    || matches!(hr.kind(), Kind::MVar(_))
                    || xr.is_empty()
                    || xl.len() < xr.len()
                {
                    continue;
                }
                let k = xr.len();
                let n = xl.len() - k;
                let mk = self.mark();
                let mut ok =
                    self.is_def_eq(&Expr::apps(hl.clone(), xl[..n].iter().cloned()), &hr)?;
                for i in 0..k {
                    if !ok {
                        break;
                    }
                    ok = self.is_def_eq(&xl[n + i], &xr[i])?;
                }
                if ok {
                    done = true;
                    solved = true;
                    break;
                }
                self.rollback(mk);
            }
            if !done {
                self.postponed.push((a, b));
            }
        }
        Ok(solved)
    }

    pub fn process_postponed(&mut self) -> MResult<Result<(), (Expr, Expr)>> {
        loop {
            let ps = std::mem::take(&mut self.postponed);
            let n = ps.len();
            if n == 0 {
                break;
            }
            let mut progress = false;
            let mut failed = None;
            for (a, b) in ps {
                let before = self.postponed.len();
                let ai = self.instantiate(&a);
                let bi = self.instantiate(&b);
                if !self.is_def_eq(&ai, &bi)? {
                    failed = Some((ai, bi));
                    break;
                }
                // Progress if it was not postponed again unchanged.
                if self.postponed.len() == before
                    || self
                        .postponed
                        .last()
                        .map(|p| p.0 != ai || p.1 != bi)
                        .unwrap_or(true)
                {
                    progress = true;
                }
            }
            if let Some(f) = failed {
                return Ok(Err(f));
            }
            if !progress {
                break;
            }
        }
        let lps = std::mem::take(&mut self.lpostponed);
        for (a, b) in lps {
            let a = self.inst_level(&a);
            let b = self.inst_level(&b);
            if !a.has_mvar() && !b.has_mvar() && !a.equiv(&b) {
                return Ok(Err((Expr::sort(a), Expr::sort(b))));
            }
            if a.has_mvar() || b.has_mvar() {
                self.lpostponed.push((a, b));
            }
        }
        Ok(Ok(()))
    }

    // ---- printing ---------------------------------------------------------------

    pub fn fvar_names(&self) -> HashMap<u64, Name> {
        self.locals
            .iter()
            .map(|(id, d)| (*id, d.name.clone()))
            .collect()
    }

    pub fn show(&self, e: &Expr) -> String {
        let e = self.instantiate(e);
        // Print holes applied to their context as just `?m`.
        let e = clean(&strip_spines(&e));
        lee_core::print::expr_to_string_with(&e, &[], &self.fvar_names())
    }
}

fn strip_spines(e: &Expr) -> Expr {
    if !e.has_mvar() {
        return e.clone();
    }
    match e.kind() {
        Kind::App(..) => {
            let (h, args) = e.unfold_apps();
            if let Kind::MVar(_) = h.kind() {
                return h;
            }
            Expr::apps(strip_spines(&h), args.iter().map(strip_spines))
        }
        Kind::Lam(b, t, body) => Expr::lam(b.clone(), strip_spines(t), strip_spines(body)),
        Kind::Pi(b, t, body) => Expr::pi(b.clone(), strip_spines(t), strip_spines(body)),
        Kind::Let(n, t, v, body) => Expr::let_(
            n.clone(),
            strip_spines(t),
            strip_spines(v),
            strip_spines(body),
        ),
        Kind::Proj(s, i, x) => Expr::proj(s.clone(), *i, strip_spines(x)),
        _ => e.clone(),
    }
}

fn binder_name(e: &Expr) -> String {
    match e.kind() {
        Kind::Lam(b, ..) | Kind::Pi(b, ..) => b.name.to_string(),
        _ => "x".into(),
    }
}

fn level_occurs(id: u64, l: &Level) -> bool {
    match l {
        Level::MVar(j) => *j == id,
        Level::Succ(a) => level_occurs(id, a),
        Level::Max(a, b) | Level::IMax(a, b) => level_occurs(id, a) || level_occurs(id, b),
        _ => false,
    }
}

pub fn is_flex(e: &Expr) -> bool {
    matches!(e.head().kind(), Kind::MVar(_))
}

pub fn mentions_mvar(e: &Expr, id: u64) -> bool {
    if !e.has_mvar() {
        return false;
    }
    match e.kind() {
        Kind::MVar(j) => *j == id,
        Kind::App(f, a) => mentions_mvar(f, id) || mentions_mvar(a, id),
        Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => mentions_mvar(t, id) || mentions_mvar(b, id),
        Kind::Let(_, t, v, b) => {
            mentions_mvar(t, id) || mentions_mvar(v, id) || mentions_mvar(b, id)
        }
        Kind::Proj(_, _, x) => mentions_mvar(x, id),
        _ => false,
    }
}

pub fn collect_fvars(e: &Expr, out: &mut Vec<u64>) {
    if !e.has_fvar() {
        return;
    }
    match e.kind() {
        Kind::FVar(x) => {
            if !out.contains(x) {
                out.push(*x)
            }
        }
        Kind::App(f, a) => {
            collect_fvars(f, out);
            collect_fvars(a, out)
        }
        Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => {
            collect_fvars(t, out);
            collect_fvars(b, out)
        }
        Kind::Let(_, t, v, b) => {
            collect_fvars(t, out);
            collect_fvars(v, out);
            collect_fvars(b, out)
        }
        Kind::Proj(_, _, x) => collect_fvars(x, out),
        _ => {}
    }
}

/// `(λ xs, b) args`, reducing as many binders as there are arguments.
pub fn beta(f: &Expr, args: &[Expr]) -> Expr {
    let mut f = f.clone();
    let mut i = 0;
    let mut pending: Vec<Expr> = Vec::new();
    while i < args.len() {
        match f.kind() {
            Kind::Lam(_, _, b) => {
                pending.push(args[i].clone());
                f = b.clone();
                i += 1;
            }
            _ => break,
        }
    }
    let f = inst_open(&f, &pending);
    let r = Expr::apps(f, args[i..].iter().cloned());
    // A lambda exposed after instantiating: keep reducing.
    if i < args.len() {
        if let Kind::App(..) = r.kind() {
            if let Kind::Lam(..) = r.head().kind() {
                let (h, rest) = r.unfold_apps();
                return beta(&h, &rest);
            }
        }
    }
    r
}

pub fn lit_of(e: &Expr) -> Option<BigNat> {
    match e.kind() {
        Kind::Nat(n) => Some((**n).clone()),
        Kind::Const(n, _) if &**n == names::NAT_ZERO => Some(BigNat::zero()),
        _ => None,
    }
}

/// `n` as `Nat.succ (n-1)` or `Nat.zero`.
pub fn nat_lit_to_ctor(e: &Expr) -> Expr {
    match e.kind() {
        Kind::Nat(n) => {
            if n.is_zero() {
                Expr::cnst(names::NAT_ZERO.into(), vec![])
            } else {
                Expr::app(
                    Expr::cnst(names::NAT_SUCC.into(), vec![]),
                    Expr::nat(n.sub(&BigNat::from_u64(1))),
                )
            }
        }
        _ => e.clone(),
    }
}

pub fn name(s: &str) -> Name {
    Rc::from(s)
}

/// Instantiates loose bound variables with values that may themselves have
/// loose bound variables (lifting them under binders).
pub fn inst_open(e: &Expr, vals: &[Expr]) -> Expr {
    if vals.iter().all(Expr::is_closed) {
        return e.instantiate(vals);
    }
    fn go(e: &Expr, k: u32, vals: &[Expr]) -> Expr {
        if e.bvar_range() <= k {
            return e.clone();
        }
        let n = vals.len() as u32;
        match e.kind() {
            Kind::BVar(i) => {
                let i = *i;
                if i < k {
                    e.clone()
                } else if i - k < n {
                    lee_core::syntax::lift(&vals[(n - 1 - (i - k)) as usize], k)
                } else {
                    Expr::bvar(i - n)
                }
            }
            Kind::App(f, a) => Expr::app(go(f, k, vals), go(a, k, vals)),
            Kind::Lam(b, t, body) => Expr::lam(b.clone(), go(t, k, vals), go(body, k + 1, vals)),
            Kind::Pi(b, t, body) => Expr::pi(b.clone(), go(t, k, vals), go(body, k + 1, vals)),
            Kind::Let(x, t, v, body) => Expr::let_(
                x.clone(),
                go(t, k, vals),
                go(v, k, vals),
                go(body, k + 1, vals),
            ),
            Kind::Proj(s, i, x) => Expr::proj(s.clone(), *i, go(x, k, vals)),
            _ => e.clone(),
        }
    }
    go(e, 0, vals)
}

/// Simplifies `max a b` to the larger side when one is always ≤ the other
/// (holes count as unknown parameters).
pub fn simp_level(l: &Level) -> Level {
    match l {
        Level::Succ(a) => Level::succ(simp_level(a)),
        Level::Max(a, b) => {
            let (a, b) = (simp_level(a), simp_level(b));
            if a.leq(&b) {
                b
            } else if b.leq(&a) {
                a
            } else if let (Level::Succ(x), Level::Succ(y)) = (&a, &b) {
                // max (x+1) (y+1) = (max x y)+1
                Level::succ(simp_level(&Level::max((**x).clone(), (**y).clone())))
            } else {
                Level::max(a, b)
            }
        }
        Level::IMax(a, b) => {
            let (a, b) = (simp_level(a), simp_level(b));
            if b.is_nonzero() {
                simp_level(&Level::max(a, b))
            } else if b.is_zero() {
                Level::Zero
            } else {
                Level::imax(a, b)
            }
        }
        _ => l.clone(),
    }
}

/// `OfNat.ofNat Nat n inst` is `n`: print it so.
pub fn clean(e: &Expr) -> Expr {
    match e.kind() {
        Kind::App(..) => {
            let (h, args) = e.unfold_apps();
            if h.const_name().map(|n| &**n) == Some("OfNat.ofNat") && args.len() == 3 {
                if let (Some("Nat"), Kind::Nat(_)) =
                    (args[0].const_name().map(|n| &**n), args[1].kind())
                {
                    return args[1].clone();
                }
            }
            Expr::apps(clean(&h), args.iter().map(clean))
        }
        Kind::Lam(b, t, body) => Expr::lam(b.clone(), clean(t), clean(body)),
        Kind::Pi(b, t, body) => Expr::pi(b.clone(), clean(t), clean(body)),
        Kind::Let(n, t, v, body) => Expr::let_(n.clone(), clean(t), clean(v), clean(body)),
        Kind::Proj(s, i, x) => Expr::proj(s.clone(), *i, clean(x)),
        _ => e.clone(),
    }
}

fn collect_mvars(e: &Expr, out: &mut Vec<u64>) {
    if !e.has_mvar() {
        return;
    }
    match e.kind() {
        Kind::MVar(j) => out.push(*j),
        Kind::App(f, a) => {
            collect_mvars(f, out);
            collect_mvars(a, out);
        }
        Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => {
            collect_mvars(t, out);
            collect_mvars(b, out);
        }
        Kind::Let(_, t, v, b) => {
            collect_mvars(t, out);
            collect_mvars(v, out);
            collect_mvars(b, out);
        }
        Kind::Proj(_, _, x) => collect_mvars(x, out),
        _ => {}
    }
}
