//! Pattern matching: compiles `match` to a case tree of `T.casesOn`.
//!
//! A split on a local `x : T ps is` whose indices `is` are distinct locals
//! generalizes every local that depends on `is` or `x` (so hypotheses about
//! `x`, and the `below` of structural recursion, are refined in each
//! branch), and substitutes the constructor's indices. Other indices go
//! through equations first (see `split_indices`).

use crate::elab::{err, merr, EResult, Elab};
use crate::meta::{nat_lit_to_ctor, Meta};
use lee_core::env::DeclKind;
use lee_core::expr::{BinderInfo, Expr, Kind};
use lee_core::level::{Level, Name};
use lee_syntax::ast::{self, Pattern, Pos};

#[derive(Clone)]
struct Clause<'s> {
    pats: Vec<Pattern>,
    binds: Vec<(String, Expr)>,
    rhs: &'s ast::Expr,
    arm: usize,
}

enum Class {
    Var(Option<String>),
    Ctor(Name, Vec<Pattern>),
    /// A character or string literal, tested with `==`.
    Lit(Pattern),
}

fn subst(e: &Expr, ids: &[u64], vals: &[Expr]) -> Expr {
    e.abstract_fvars(ids).instantiate(vals)
}

impl<'a> Elab<'a> {
    pub fn elab_match(
        &mut self,
        discrs: &[ast::Expr],
        arms: &[ast::Arm],
        expected: &Expr,
        pos: Pos,
    ) -> EResult<Expr> {
        let mut goal = self.m.instantiate(expected);
        if crate::meta::is_flex(&goal) {
            // Solve what can be solved first; if the type is still unknown,
            // the arms decide it (the motive does not depend on the
            // discriminants).
            self.synthesize(false)?;
            goal = self.m.instantiate(&goal);
        }
        // Discriminants that are not locals become new locals, abstracted
        // in the goal.
        let mut vars = Vec::new();
        let mut gen: Vec<(Expr, Expr)> = Vec::new();
        for d in discrs {
            let (v, ty) = self.elab(d, None)?;
            let v = self.m.instantiate(&v);
            let is_local = matches!(v.kind(), Kind::FVar(id) if self.m.locals[id].val.is_none());
            if is_local {
                vars.push(v);
            } else {
                let x = self.m.push_local("x✝", ty, None, BinderInfo::Default);
                goal = crate::elab::replace_term(&goal, &v, &x);
                gen.push((x.clone(), v));
                vars.push(x);
            }
        }
        // A `let`-bound discriminant (`let after := …; match after`) was
        // generalized like any term, but a hole made before the match
        // depends on the `let` variable itself: drop it too, as a local
        // discriminant is dropped.
        let drop: Vec<u64> = vars
            .iter()
            .chain(gen.iter().map(|(_, v)| v))
            .filter_map(|v| match v.kind() {
                Kind::FVar(id) => Some(*id),
                _ => None,
            })
            .collect();
        self.m.prune(&goal, &drop);
        let goal = self.m.instantiate(&goal);

        let r = self.elab_match_on(vars, arms, &goal, pos);
        let xs: Vec<Expr> = gen.iter().map(|(x, _)| x.clone()).collect();
        let r = r.map(|t| self.m.mk_lam(&xs, t));
        self.m.pop_locals(xs.len());
        let f = r?;
        Ok(Expr::apps(f, gen.into_iter().map(|(_, v)| v)))
    }

    /// Matches the locals `vars` against the arms.
    pub fn elab_match_on(
        &mut self,
        vars: Vec<Expr>,
        arms: &[ast::Arm],
        goal: &Expr,
        pos: Pos,
    ) -> EResult<Expr> {
        let mut clauses = Vec::new();
        for (i, a) in arms.iter().enumerate() {
            if a.pats.len() != vars.len() {
                return err(
                    a.pos,
                    format!(
                        "this arm has {} patterns, expected {}",
                        a.pats.len(),
                        vars.len()
                    ),
                );
            }
            clauses.push(Clause {
                pats: a.pats.clone(),
                binds: vec![],
                rhs: &a.rhs,
                arm: i,
            });
        }
        let mut used = vec![false; arms.len()];
        let goal = self.m.instantiate(goal);
        let orig = vars.clone();
        let r = self.compile(vars, orig, clauses, goal, &mut used, pos)?;
        if let Some(i) = used
            .iter()
            .position(|u| !u)
            .filter(|_| !self.allow_redundant)
        {
            return err(
                arms[i].pos,
                "redundant alternative: earlier arms cover every case it matches",
            );
        }
        Ok(r)
    }

    fn ctor_of(&self, name: &str, ind: &Name) -> Option<Name> {
        let strip = name.strip_prefix('.').unwrap_or(name);
        let mut cands = vec![format!("{ind}.{strip}")];
        if !name.starts_with('.') {
            if let Some(g) = self.st.resolve_global(name) {
                cands.push(g.to_string());
            }
        }
        for c in cands {
            let mut d = self.st.env.get(&c);
            // `abbrev Unit.unit := PUnit.unit`: through abbreviations whose
            // body is a constructor.
            for _ in 0..8 {
                match d.map(|d| &d.kind) {
                    Some(DeclKind::Def {
                        value,
                        transparency: lee_core::env::Transparency::Abbrev,
                        ..
                    }) => {
                        let mut v = value.clone();
                        while let Kind::Lam(_, _, b) = v.kind() {
                            v = b.clone();
                        }
                        match v.head().const_name() {
                            Some(n) => d = self.st.env.get(n),
                            None => break,
                        }
                    }
                    _ => break,
                }
            }
            if let Some(d) = d {
                if let DeclKind::Ctor { induct, .. } = &d.kind {
                    if induct == ind {
                        return Some(d.name.clone());
                    }
                }
            }
        }
        None
    }

    /// Classifies a pattern against a column of type `ty`.
    fn classify(&mut self, p: &Pattern, ty: &Expr, pos: Pos) -> EResult<Class> {
        Ok(match p {
            Pattern::Wild(_) | Pattern::Inaccessible(_) => Class::Var(None),
            Pattern::As(..) => Class::Var(None),
            Pattern::Var(s, _) => {
                let ind = self.ind_of(ty, pos)?;
                match ind.and_then(|i| self.ctor_of(s, &i)) {
                    Some(c) => Class::Ctor(c, vec![]),
                    None => {
                        if s.starts_with('.') {
                            return err(p.pos(), format!("unknown constructor `{s}`"));
                        }
                        Class::Var(Some(s.clone()))
                    }
                }
            }
            Pattern::Ctor(s, args, ppos) => {
                let Some(ind) = self.ind_of(ty, pos)? else {
                    return err(
                        *ppos,
                        format!("`{s}` pattern against a value of type `{}`", self.show(ty)),
                    );
                };
                match self.ctor_of(s, &ind) {
                    Some(c) => Class::Ctor(c, args.clone()),
                    None => return err(*ppos, format!("`{s}` is not a constructor of `{ind}`")),
                }
            }
            Pattern::Num(n, ppos) => {
                if self.ind_of(ty, pos)?.as_deref() != Some("Nat") {
                    return err(
                        *ppos,
                        "numeric patterns need a `Nat` (other types arrive in M4)",
                    );
                }
                let n: u64 = n.parse().map_err(|_| crate::elab::ElabError {
                    pos: *ppos,
                    msg: "numeral too large for a pattern".into(),
                    auto: None,
                })?;
                if n == 0 {
                    Class::Ctor("Nat.zero".into(), vec![])
                } else {
                    Class::Ctor(
                        "Nat.succ".into(),
                        vec![Pattern::Num((n - 1).to_string(), *ppos)],
                    )
                }
            }
            Pattern::Add(inner, k, ppos) => {
                let k: u64 = k.parse().unwrap_or(0);
                if k == 0 {
                    return self.classify(inner, ty, pos);
                }
                let sub = if k == 1 {
                    (**inner).clone()
                } else {
                    Pattern::Add(inner.clone(), (k - 1).to_string(), *ppos)
                };
                Class::Ctor("Nat.succ".into(), vec![sub])
            }
            Pattern::Anon(items, ppos) => {
                let Some(ind) = self.ind_of(ty, pos)? else {
                    return err(*ppos, "`⟨...⟩` pattern against an unknown type");
                };
                let Some(DeclKind::Inductive { ctors, .. }) =
                    self.st.env.get(&ind).map(|d| &d.kind)
                else {
                    return err(*ppos, "`⟨...⟩` needs an inductive type");
                };
                if ctors.len() != 1 {
                    return err(
                        *ppos,
                        format!("`⟨...⟩` pattern: `{ind}` has {} constructors", ctors.len()),
                    );
                }
                Class::Ctor(ctors[0].clone(), items.clone())
            }
            Pattern::Str(..) | Pattern::Char(..) => return Ok(Class::Lit(p.clone())),
        })
    }

    fn ind_of(&mut self, ty: &Expr, pos: Pos) -> EResult<Option<Name>> {
        let mut w = self.whnf(ty, pos)?;
        if crate::meta::is_flex(&w) {
            // Unknown so far: solve what is pending, approximating if stuck.
            self.synthesize(false)?;
            self.m.approx = true;
            let r = self.m.process_postponed();
            self.m.approx = false;
            merr(pos, r)?.ok();
            let t = self.m.instantiate(ty);
            w = self.whnf(&t, pos)?;
        }
        let h = w.head().const_name().cloned();
        Ok(h.filter(|n| {
            matches!(
                self.st.env.get(n).map(|d| &d.kind),
                Some(DeclKind::Inductive { .. })
            )
        }))
    }

    /// Spreads the explicit subpatterns of a constructor over its fields.
    fn field_patterns(&self, ctor: &Name, sub: Vec<Pattern>, pos: Pos) -> EResult<Vec<Pattern>> {
        let d = self.st.env.get(ctor).unwrap();
        let DeclKind::Ctor {
            nparams, nfields, ..
        } = d.kind
        else {
            unreachable!()
        };
        let mut infos = Vec::new();
        let mut t = d.ty.clone();
        let mut i = 0;
        while let Kind::Pi(b, _, body) = t.kind() {
            if i >= nparams {
                infos.push(b.info);
            }
            i += 1;
            t = body.clone();
        }
        let nexplicit = infos.iter().filter(|b| **b == BinderInfo::Default).count();
        if sub.len() == nfields && nexplicit != nfields {
            // All fields given, implicit ones included.
            return Ok(sub);
        }
        let sub = if sub.len() > nexplicit && nexplicit > 0 {
            // ⟨a, b, c⟩ into ⟨a, ⟨b, c⟩⟩
            let mut v: Vec<Pattern> = sub[..nexplicit - 1].to_vec();
            v.push(Pattern::Anon(sub[nexplicit - 1..].to_vec(), pos));
            v
        } else {
            sub
        };
        if sub.len() != nexplicit {
            return err(pos, format!("constructor `{ctor}` takes {nexplicit} explicit arguments in a pattern, given {}", sub.len()));
        }
        let mut it = sub.into_iter();
        Ok(infos
            .iter()
            .map(|b| {
                if *b == BinderInfo::Default {
                    it.next().unwrap()
                } else {
                    Pattern::Wild(pos)
                }
            })
            .collect())
    }

    /// Column `j` starts with the literal `lit`: `cond (x == lit) yes no`,
    /// `yes` from the rows that match it, `no` from the rest.
    #[allow(clippy::too_many_arguments)]
    fn compile_lit(
        &mut self,
        vars: Vec<Expr>,
        orig: Vec<Expr>,
        clauses: Vec<Clause>,
        goal: Expr,
        used: &mut [bool],
        j: usize,
        lit: Pattern,
        pos: Pos,
    ) -> EResult<Expr> {
        let x = self.m.instantiate(&vars[j]);
        let ty = self.infer(&x, pos)?;
        let same = |p: &Pattern| match (p, &lit) {
            (Pattern::Char(a, _), Pattern::Char(b, _)) => a == b,
            (Pattern::Str(a, _), Pattern::Str(b, _)) => a == b,
            (Pattern::Num(a, _), Pattern::Num(b, _)) => a == b,
            _ => false,
        };
        let mut yes = Vec::new();
        let mut no = Vec::new();
        for cl in clauses {
            let p = cl.pats[j].clone();
            let class = match strip_as(&p) {
                Pattern::Num(..) => Class::Lit(strip_as(&p).clone()),
                q => self.classify(q, &ty, pos)?,
            };
            match class {
                Class::Lit(l) => {
                    if same(&l) {
                        let mut c = cl.clone();
                        bind_as(&p, &x, &mut c.binds);
                        c.pats.remove(j);
                        yes.push(c);
                    } else {
                        no.push(cl);
                    }
                }
                Class::Var(v) => {
                    let mut c = cl.clone();
                    bind_as(&p, &x, &mut c.binds);
                    if let Some(v) = v {
                        c.binds.push((v, x.clone()));
                    }
                    c.pats.remove(j);
                    yes.push(c);
                    no.push(cl);
                }
                Class::Ctor(..) => {
                    return err(
                        p.pos(),
                        "a constructor pattern cannot be mixed with literal patterns in one column",
                    )
                }
            }
        }
        let lit_e = match &lit {
            Pattern::Char(c, p) => ast::Expr {
                pos: *p,
                kind: ast::ExprKind::Char(*c),
            },
            Pattern::Str(s, p) => ast::Expr {
                pos: *p,
                kind: ast::ExprKind::Str(s.clone()),
            },
            Pattern::Num(n, p) => ast::Expr {
                pos: *p,
                kind: ast::ExprKind::Num(n.clone()),
            },
            _ => unreachable!(),
        };
        let lv = self.check(&lit_e, &ty)?;
        let mut vars2 = vars.clone();
        vars2.remove(j);
        let yes_e = self.compile(vars2, orig.clone(), yes, goal.clone(), used, pos)?;
        let no_e = self.compile(vars, orig, no, goal.clone(), used, pos)?;
        // `BEq (α : Type u)`: one level below the sort of `α`.
        let u = match crate::meta::simp_level(&merr(pos, self.m.sort_level(&ty))?) {
            lee_core::Level::Succ(l) => (*l).clone(),
            _ => return err(pos, "literal patterns need a type in `Type`"),
        };
        let beq_ty = self.mk_app_const("BEq", vec![u.clone()], vec![ty.clone()]);
        let Some(inst) = self.synth(&beq_ty, &self.m.live.clone(), 0, pos)? else {
            return err(
                pos,
                format!("literal patterns need `BEq {}`", self.show(&ty)),
            );
        };
        let test = self.mk_app_const("BEq.beq", vec![u], vec![ty, inst, x, lv]);
        let gl = merr(pos, self.m.sort_level(&goal))?;
        Ok(self.mk_app_const("cond", vec![gl], vec![goal, test, yes_e, no_e]))
    }

    fn compile(
        &mut self,
        vars: Vec<Expr>,
        orig: Vec<Expr>,
        clauses: Vec<Clause>,
        goal: Expr,
        used: &mut [bool],
        pos: Pos,
    ) -> EResult<Expr> {
        if let Some(hid) = self.pending_eq() {
            return self.solve_eq(hid, vars, orig, clauses, goal, used, pos);
        }
        if clauses.is_empty() && !self.absurd_try {
            // No arm is left: the case is still covered if some variable
            // of an indexed family has no possible constructor.
            for j in 0..vars.len() {
                let v = self.m.instantiate(&vars[j]);
                let Kind::FVar(vid) = v.kind() else {
                    continue;
                };
                let ty = self.infer(&v, pos)?;
                let w = self.whnf(&ty, pos)?;
                let Some(n) = w.head().const_name() else {
                    continue;
                };
                let indexed = matches!(
                    self.st.env.get(n).map(|d| &d.kind),
                    Some(DeclKind::Inductive { nindices, .. }) if *nindices > 0
                );
                if !indexed {
                    continue;
                }
                self.absurd_try = true;
                let r = self.split(
                    *vid,
                    j,
                    vars.clone(),
                    orig.clone(),
                    vec![],
                    goal.clone(),
                    used,
                    pos,
                );
                self.absurd_try = false;
                if let Ok(t) = r {
                    return Ok(t);
                }
            }
        }
        let Some(first) = clauses.first() else {
            let shown: Vec<String> = orig
                .iter()
                .map(|v| self.show(&self.m.instantiate(v)))
                .collect();
            return err(pos, format!("missing cases: {}", shown.join(", ")));
        };
        // A column where the first clause has a constructor.
        let mut split = None;
        for (j, p) in first.pats.iter().enumerate() {
            let p = strip_as(p);
            let ty = self.infer(&vars[j], pos)?;
            if let Class::Ctor(..) | Class::Lit(..) = self.classify(p, &ty, pos)? {
                split = Some(j);
                break;
            }
        }
        if let Some(j) = split {
            let ty = self.infer(&vars[j], pos)?;
            if let Class::Lit(lit) = self.classify(strip_as(&first.pats[j]), &ty, pos)? {
                return self.compile_lit(vars, orig, clauses, goal, used, j, lit, pos);
            }
            // Large numerals (`| 384 => …`) compared with `==`: as
            // constructors they would nest one `Nat.succ` per unit. Only
            // when the column has nothing but numerals and variables.
            if let Pattern::Num(..) = strip_as(&first.pats[j]) {
                let big = |p: &Pattern| matches!(p, Pattern::Num(n, _) if n.parse::<u64>().map_or(true, |k| k >= 64));
                let simple = |p: &Pattern| {
                    matches!(
                        strip_as(p),
                        Pattern::Num(..) | Pattern::Var(..) | Pattern::Wild(..)
                    )
                };
                if clauses.iter().any(|c| big(strip_as(&c.pats[j])))
                    && clauses.iter().all(|c| simple(&c.pats[j]))
                {
                    let lit = strip_as(&first.pats[j]).clone();
                    return self.compile_lit(vars, orig, clauses, goal, used, j, lit, pos);
                }
            }
        }
        let Some(j) = split else {
            // Every pattern is a variable: this clause wins.
            let c = first.clone();
            let mut binds = c.binds.clone();
            for (k, p) in c.pats.iter().enumerate() {
                collect_var_binds(p, &vars[k], &mut binds);
            }
            used[c.arm] = true;
            let n = binds.len();
            for (name, v) in binds {
                self.scope.push((name, v));
            }
            let r = self.check(c.rhs, &goal);
            let k = self.scope.len() - n;
            self.scope.truncate(k);
            return r;
        };
        let x = self.m.instantiate(&vars[j]);
        let xw = self.whnf(&x, pos)?;
        let xw = nat_lit_to_ctor(&xw);
        if let Some((c, fields)) = self.ctor_app(&xw) {
            // A known constructor: decompose without splitting.
            let mut out = Vec::new();
            for mut cl in clauses {
                let p = cl.pats[j].clone();
                bind_as(&p, &x, &mut cl.binds);
                let ty = self.infer(&x, pos)?;
                match self.classify(strip_as(&p), &ty, pos)? {
                    Class::Ctor(c2, sub) => {
                        if c2 != c {
                            continue;
                        }
                        let sub = self.field_patterns(&c, sub, p.pos())?;
                        cl.pats.splice(j..j + 1, sub);
                    }
                    Class::Var(v) => {
                        if let Some(v) = v {
                            cl.binds.push((v, x.clone()));
                        }
                        cl.pats
                            .splice(j..j + 1, fields.iter().map(|_| Pattern::Wild(pos)));
                    }
                    Class::Lit(_) => {
                        return err(
                            p.pos(),
                            "a literal pattern cannot be mixed with constructor patterns here",
                        );
                    }
                }
                out.push(cl);
            }
            let mut vars2 = vars.clone();
            vars2.splice(j..j + 1, fields);
            return self.compile(vars2, orig, out, goal, used, pos);
        }
        let Kind::FVar(xid) = x.kind() else {
            return err(
                pos,
                format!("dependent elimination failed: cannot match on `{}` (only variables and constructors can be split)", self.show(&x)),
            );
        };
        self.split(*xid, j, vars, orig, clauses, goal, used, pos)
    }

    /// `c ps fields` → (c, fields)
    fn ctor_app(&self, e: &Expr) -> Option<(Name, Vec<Expr>)> {
        let (h, args) = e.unfold_apps();
        let n = h.const_name()?;
        let d = self.st.env.get(n)?;
        let DeclKind::Ctor {
            nparams, nfields, ..
        } = d.kind
        else {
            return None;
        };
        if args.len() != nparams + nfields {
            return None;
        }
        Some((n.clone(), args[nparams..].to_vec()))
    }

    #[allow(clippy::too_many_arguments)]
    fn split(
        &mut self,
        xid: u64,
        j: usize,
        vars: Vec<Expr>,
        orig: Vec<Expr>,
        clauses: Vec<Clause>,
        goal: Expr,
        used: &mut [bool],
        pos: Pos,
    ) -> EResult<Expr> {
        let x = Expr::fvar(xid);
        let xty = self.m.instantiate(&self.m.locals[&xid].ty.clone());
        let w = self.whnf(&xty, pos)?;
        let (h, args) = w.unfold_apps();
        let Kind::Const(ind, ind_ls) = h.kind() else {
            return err(
                pos,
                format!("cannot match on a value of type `{}`", self.show(&xty)),
            );
        };
        let (ind, ind_ls) = (ind.clone(), ind_ls.to_vec());
        let Some(DeclKind::Inductive {
            nparams,
            nindices,
            ctors,
            ..
        }) = self.st.env.get(&ind).map(|d| d.kind.clone())
        else {
            return err(
                pos,
                format!("cannot match on a value of type `{}`", self.show(&xty)),
            );
        };
        let ps: Vec<Expr> = args[..nparams].to_vec();
        let is: Vec<Expr> = args[nparams..nparams + nindices].to_vec();
        let mut is_ids = Vec::new();
        let mut plain = true;
        for i in &is {
            match i.kind() {
                Kind::FVar(id) if self.m.locals[id].val.is_none() && !is_ids.contains(id) => {
                    is_ids.push(*id)
                }
                _ => plain = false,
            }
        }
        if plain
            && ps
                .iter()
                .any(|p| is_ids.iter().any(|id| p.mentions_fvar(*id)))
        {
            plain = false;
        }
        if plain {
            // An index declared after the matched value cannot be generalized
            // with it; go through equations instead.
            let px = self.m.live.iter().position(|l| *l == xid);
            if is_ids
                .iter()
                .any(|id| self.m.live.iter().position(|l| l == id) > px)
            {
                plain = false;
            }
        }
        if !plain {
            return self.split_indices(xid, j, vars, orig, clauses, goal, used, pos);
        }
        let cases_on: Name = format!("{ind}.casesOn").into();
        let Some(cdecl) = self.st.env.get(&cases_on) else {
            return err(pos, format!("`{cases_on}` does not exist"));
        };
        let large = cdecl.lparams.len() > ind_ls.len();
        // The locals to generalize.
        let mut gen_ids: Vec<u64> = is_ids.clone();
        gen_ids.push(xid);
        let start = self
            .m
            .live
            .iter()
            .position(|id| gen_ids.contains(id))
            .unwrap_or(self.m.live.len());
        let mut rest: Vec<u64> = Vec::new();
        // Let-bound locals that depend on the matched value: each branch
        // defines them again with the constructor in place of the value
        // (`lets`); the motive sees their values. `deps` is both, in order.
        let mut lets: Vec<u64> = Vec::new();
        let mut deps_in_order: Vec<u64> = Vec::new();
        let tail: Vec<u64> = self.m.live[start..].to_vec();
        for id in tail {
            if gen_ids.contains(&id) || rest.contains(&id) || lets.contains(&id) {
                continue;
            }
            let d = &self.m.locals[&id];
            let mut dep_ids = gen_ids.clone();
            dep_ids.extend(rest.iter().copied());
            dep_ids.extend(lets.iter().copied());
            let ty = self.m.instantiate(&d.ty);
            let deps = dep_ids.iter().any(|g| ty.mentions_fvar(*g))
                || d.val
                    .as_ref()
                    .map(|v| dep_ids.iter().any(|g| v.mentions_fvar(*g)))
                    .unwrap_or(false);
            if deps {
                if d.val.is_some() {
                    lets.push(id);
                } else {
                    rest.push(id);
                }
                deps_in_order.push(id);
            }
        }
        let rest_fv: Vec<Expr> = rest.iter().map(|id| Expr::fvar(*id)).collect();
        let is_fv: Vec<Expr> = is_ids.iter().map(|id| Expr::fvar(*id)).collect();
        // The motive cannot mention the lets: put their values in (the last
        // first, since a later one may use an earlier one), before the
        // generalized locals are abstracted, since a value may mention them
        // (a structural recursion's `motive` mentions its fixed arguments).
        let let_vals: Vec<(u64, Expr)> = lets
            .iter()
            .map(|l| {
                (
                    *l,
                    self.m.instantiate(self.m.locals[l].val.as_ref().unwrap()),
                )
            })
            .collect();
        let unlet = |e: &Expr| {
            let mut e = e.clone();
            for (l, v) in let_vals.iter().rev() {
                e = subst(&e, &[*l], std::slice::from_ref(v));
            }
            e
        };
        let mut body_ty = unlet(&goal).abstract_fvars(&rest);
        for (i, id) in rest.iter().enumerate().rev() {
            let d = &self.m.locals[id];
            let ty = unlet(&self.m.instantiate(&d.ty)).abstract_fvars(&rest[..i]);
            let b = lee_core::expr::Binder {
                name: d.name.clone(),
                mult: d.mult,
                info: d.info,
            };
            body_ty = Expr::pi(b, ty, body_ty);
        }
        let level = merr(pos, self.m.sort_level(&body_ty))?;
        let mut motive_xs = is_fv.clone();
        motive_xs.push(x.clone());
        let motive = self.m.mk_motive(&motive_xs, body_ty);
        let mut cls: Vec<Level> = Vec::new();
        if large {
            cls.push(level);
        } else if !self.m.level_eq(&level, &Level::Zero) {
            return err(pos, format!("cannot match on a proof of `{}` to build data: `{ind}` only eliminates into `Prop`", self.show(&xty)));
        }
        cls.extend(ind_ls.iter().cloned());
        let mut minors = Vec::new();
        let saved_live = self.m.live.clone();
        let saved_scope = self.scope.clone();
        for c in &ctors {
            let cd = self.st.env.get(c).unwrap();
            let DeclKind::Ctor { nfields, .. } = cd.kind else {
                unreachable!()
            };
            let mut cty = cd.ty.instantiate_levels(&cd.lparams, &ind_ls);
            for p in &ps {
                let w = self.whnf(&cty, pos)?;
                let Kind::Pi(_, _, b) = w.kind() else {
                    unreachable!()
                };
                cty = b.instantiate1(p);
            }
            // Remove the generalized locals, add the fields.
            self.m
                .live
                .retain(|id| !gen_ids.contains(id) && !rest.contains(id) && !lets.contains(id));
            let mut fields = Vec::new();
            for _ in 0..nfields {
                let w = self.whnf(&cty, pos)?;
                let Kind::Pi(b, d, body) = w.kind() else {
                    unreachable!()
                };
                let f = self
                    .m
                    .push_local(&b.name, d.clone(), None, BinderInfo::Default);
                cty = body.instantiate1(&f);
                fields.push(f);
            }
            let cw = self.whnf(&cty, pos)?;
            let (_, cargs) = cw.unfold_apps();
            let c_is: Vec<Expr> = cargs[nparams..].to_vec();
            let c_val = Expr::apps(
                Expr::apps(Expr::cnst(c.clone(), ind_ls.clone()), ps.clone()),
                fields.clone(),
            );
            // σ: is ↦ c_is, x ↦ c_val, rest ↦ rest'
            let mut ids: Vec<u64> = is_ids.clone();
            ids.push(xid);
            let mut vals: Vec<Expr> = c_is.clone();
            vals.push(c_val.clone());
            let mut rest_new = Vec::new();
            for r in &deps_in_order {
                let d = self.m.locals[r].clone();
                let ty = subst(&self.m.instantiate(&d.ty), &ids, &vals);
                let name = if &*d.name == EQ_WAIT {
                    EQ_MARK
                } else {
                    &*d.name
                };
                let val = d
                    .val
                    .as_ref()
                    .map(|v| subst(&self.m.instantiate(v), &ids, &vals));
                let nr = self.m.push_local_m(name, ty, val, d.info, d.mult);
                ids.push(*r);
                vals.push(nr.clone());
                rest_new.push(nr);
            }
            let goal2 = subst(&goal, &ids, &vals);
            for (_, v) in self.scope.iter_mut() {
                *v = subst(v, &ids, &vals);
            }
            // The clauses for this constructor.
            let mut cl2 = Vec::new();
            for cl in &clauses {
                let mut cl = cl.clone();
                let p = cl.pats[j].clone();
                bind_as(&p, &c_val, &mut cl.binds);
                for (_, v) in cl.binds.iter_mut() {
                    *v = subst(v, &ids, &vals);
                }
                let ty = subst(&self.infer(&vars[j], pos)?, &ids, &vals);
                match self.classify(strip_as(&p), &ty, pos)? {
                    Class::Ctor(c2, sub) => {
                        if &c2 != c {
                            continue;
                        }
                        let sub = self.field_patterns(c, sub, p.pos())?;
                        cl.pats.splice(j..j + 1, sub);
                    }
                    Class::Var(v) => {
                        if let Some(v) = v {
                            cl.binds.push((v, c_val.clone()));
                        }
                        cl.pats
                            .splice(j..j + 1, fields.iter().map(|_| Pattern::Wild(pos)));
                    }
                    Class::Lit(_) => {
                        return err(
                            p.pos(),
                            "a literal pattern cannot be mixed with constructor patterns in one column",
                        );
                    }
                }
                cl2.push(cl);
            }
            let mut vars2: Vec<Expr> = vars.iter().map(|v| subst(v, &ids, &vals)).collect();
            vars2.splice(j..j + 1, fields.clone());
            let orig2: Vec<Expr> = orig.iter().map(|v| subst(v, &ids, &vals)).collect();
            let r = self.compile(vars2, orig2, cl2, goal2, used, pos);
            let mut lam_xs = fields.clone();
            lam_xs.extend(rest_new.iter().cloned());
            let r = r.map(|b| self.m.mk_lam(&lam_xs, b));
            self.m.live = saved_live.clone();
            self.scope = saved_scope.clone();
            minors.push(r?);
        }
        let mut t = Expr::apps(Expr::cnst(cases_on, cls), ps);
        t = Expr::app(t, motive);
        t = Expr::apps(t, is_fv);
        t = Expr::app(t, x);
        t = Expr::apps(t, minors);
        t = Expr::apps(t, rest_fv);
        Ok(t)
    }
}

fn strip_as(p: &Pattern) -> &Pattern {
    match p {
        Pattern::As(_, inner, _) => strip_as(inner),
        _ => p,
    }
}

fn bind_as(p: &Pattern, v: &Expr, binds: &mut Vec<(String, Expr)>) {
    if let Pattern::As(n, inner, _) = p {
        binds.push((n.clone(), v.clone()));
        bind_as(inner, v, binds);
    }
}

fn collect_var_binds(p: &Pattern, v: &Expr, binds: &mut Vec<(String, Expr)>) {
    match p {
        Pattern::As(n, inner, _) => {
            binds.push((n.clone(), v.clone()));
            collect_var_binds(inner, v, binds)
        }
        Pattern::Var(s, _) => binds.push((s.clone(), v.clone())),
        _ => {}
    }
}

/// The name of an index equation still to solve, and of a solved one.
const EQ_MARK: &str = "h✝idx";
const EQ_DONE: &str = "h✝";
/// An equation waiting for the split that makes it pending.
const EQ_WAIT: &str = "h✝idx0";

/// Index unification. A split on `x : I ps ts` whose indices `ts` are not
/// distinct variables goes through fresh indices `is'`, a fresh `x' : I ps
/// is'` and equations `h : is' = ts`; the original `x` becomes the cast of
/// `x'` along the equations. After the split on `x'`, every branch solves
/// its equations before matching on: by substitution (one side a
/// variable), injection (the same constructor on both sides), conflict
/// (different constructors: the branch is impossible and needs no arm) or
/// deletion (both sides equal).
impl<'a> Elab<'a> {
    fn pending_eq(&self) -> Option<u64> {
        // The newest first: injection adds equations that must be solved
        // before the one they came from is looked at again.
        self.m
            .live
            .iter()
            .rev()
            .copied()
            .find(|id| &*self.m.locals[id].name == EQ_MARK)
    }

    fn mark_done(&mut self, id: u64) {
        if let Some(d) = self.m.locals.get_mut(&id) {
            d.name = EQ_DONE.into();
        }
    }

    fn eq_ty(&mut self, a: &Expr, b: &Expr, pos: Pos) -> EResult<Expr> {
        let t = self.infer(a, pos)?;
        let l = merr(pos, self.m.sort_level(&t))?;
        Ok(self.mk_app_const("Eq", vec![l], vec![t, a.clone(), b.clone()]))
    }

    #[allow(clippy::too_many_arguments)]
    fn split_indices(
        &mut self,
        xid: u64,
        j: usize,
        vars: Vec<Expr>,
        orig: Vec<Expr>,
        clauses: Vec<Clause>,
        goal: Expr,
        used: &mut [bool],
        pos: Pos,
    ) -> EResult<Expr> {
        let x = Expr::fvar(xid);
        let xdecl = self.m.locals[&xid].clone();
        let xty = self.m.instantiate(&xdecl.ty);
        let w = self.whnf(&xty, pos)?;
        let (h, args) = w.unfold_apps();
        let Kind::Const(ind, ind_ls) = h.kind() else {
            unreachable!()
        };
        let (ind, ind_ls) = (ind.clone(), ind_ls.to_vec());
        let d = self.st.env.get(&ind).unwrap().clone();
        let DeclKind::Inductive {
            nparams, nindices, ..
        } = d.kind
        else {
            unreachable!()
        };
        let ps: Vec<Expr> = args[..nparams].to_vec();
        let ts: Vec<Expr> = args[nparams..nparams + nindices].to_vec();
        let xlevel = merr(pos, self.m.sort_level(&xty))?;
        // The locals after `x` that depend on it.
        let xpos = self.m.live.iter().position(|l| *l == xid).unwrap();
        let mut rest: Vec<u64> = Vec::new();
        for id in self.m.live[xpos + 1..].iter().copied() {
            let dd = &self.m.locals[&id];
            let ty = self.m.instantiate(&dd.ty);
            let dep = ty.mentions_fvar(xid) || rest.iter().any(|r| ty.mentions_fvar(*r));
            let vdep = dd
                .val
                .as_ref()
                .map(|v| v.mentions_fvar(xid) || rest.iter().any(|r| v.mentions_fvar(*r)))
                .unwrap_or(false);
            if dep || vdep {
                if dd.val.is_some() {
                    return err(
                        pos,
                        format!(
                            "cannot match: the let-bound `{}` depends on the matched value",
                            dd.name
                        ),
                    );
                }
                rest.push(id);
            }
        }
        // Fresh indices, x', equations.
        let mut ity = d.ty.instantiate_levels(&d.lparams, &ind_ls);
        for p in &ps {
            let w = self.whnf(&ity, pos)?;
            let Kind::Pi(_, _, b) = w.kind() else {
                unreachable!()
            };
            ity = b.instantiate1(p);
        }
        let mut new_is = Vec::new();
        let mut doms = Vec::new();
        for (k, t) in ts.iter().enumerate() {
            let w = self.whnf(&ity, pos)?;
            let Kind::Pi(_, dom, body) = w.kind() else {
                unreachable!()
            };
            let tty = self.infer(t, pos)?;
            if !merr(pos, self.m.is_def_eq(&tty, dom))? {
                return err(
                    pos,
                    format!(
                        "dependent elimination failed: the type of the index `{}` depends on an earlier index",
                        self.show(t)
                    ),
                );
            }
            let i2 = self
                .m
                .push_local(&format!("i✝{k}"), dom.clone(), None, BinderInfo::Default);
            ity = body.instantiate1(&i2);
            doms.push(dom.clone());
            new_is.push(i2);
        }
        let x2_ty = Expr::apps(
            Expr::cnst(ind.clone(), ind_ls.clone()),
            ps.iter().chain(new_is.iter()).cloned(),
        );
        let x2 = self
            .m
            .push_local_m(&xdecl.name, x2_ty, None, BinderInfo::Default, xdecl.mult);
        let mut hs = Vec::new();
        for (i2, t) in new_is.iter().zip(&ts) {
            let ety = self.eq_ty(i2, t, pos)?;
            hs.push(self.m.push_local(EQ_MARK, ety, None, BinderInfo::Default));
        }
        // cast x' : I ps ts
        let mut cast = x2.clone();
        for k in 0..ts.len() {
            let lk = merr(pos, self.m.sort_level(&doms[k]))?;
            let y = self
                .m
                .push_local("y✝", doms[k].clone(), None, BinderInfo::Default);
            let ey = self.eq_ty(&new_is[k], &y, pos)?;
            let e = self.m.push_local("e✝", ey, None, BinderInfo::Default);
            let idx: Vec<Expr> = ts[..k]
                .iter()
                .cloned()
                .chain(std::iter::once(y.clone()))
                .chain(new_is[k + 1..].iter().cloned())
                .collect();
            let mty = Expr::apps(
                Expr::cnst(ind.clone(), ind_ls.clone()),
                ps.iter().cloned().chain(idx),
            );
            let motive = self.m.mk_motive(&[y, e], mty);
            self.m.pop_locals(2);
            cast = self.mk_app_const(
                "Eq.rec",
                vec![xlevel.clone(), lk],
                vec![
                    doms[k].clone(),
                    new_is[k].clone(),
                    motive,
                    cast,
                    ts[k].clone(),
                    hs[k].clone(),
                ],
            );
        }
        // The dependents of x, over the cast.
        let mut from = vec![xid];
        let mut to = vec![cast.clone()];
        let mut rest2 = Vec::new();
        for id in &rest {
            let dd = self.m.locals[id].clone();
            let ty = subst(&self.m.instantiate(&dd.ty), &from, &to);
            let r2 = self.m.push_local_m(&dd.name, ty, None, dd.info, dd.mult);
            from.push(*id);
            to.push(r2.clone());
            rest2.push(r2);
        }
        let goal2 = subst(&goal, &from, &to);
        let mut vars2: Vec<Expr> = vars.iter().map(|v| subst(v, &from, &to)).collect();
        vars2[j] = x2.clone();
        let orig2: Vec<Expr> = orig
            .iter()
            .map(|v| subst(&subst(v, &[xid], std::slice::from_ref(&x2)), &from, &to))
            .collect();
        let saved_scope = self.scope.clone();
        for (_, v) in self.scope.iter_mut() {
            *v = subst(v, &from, &to);
        }
        let clauses2: Vec<Clause> = clauses
            .into_iter()
            .map(|mut c| {
                for (_, v) in c.binds.iter_mut() {
                    *v = subst(v, &from, &to);
                }
                c
            })
            .collect();
        // The equations mention only `is'`: they are generalized by the
        // split on x' and solved in each branch. Until then they are not
        // pending (solving `is' = ts` now would undo the generalization).
        for hid in hs.iter().map(Meta::fvar_id) {
            if let Some(d) = self.m.locals.get_mut(&hid) {
                d.name = EQ_WAIT.into();
            }
        }
        let x2id = Meta::fvar_id(&x2);
        let r = self.split(x2id, j, vars2, orig2, clauses2, goal2, used, pos);
        self.scope = saved_scope;
        let mut lam_xs = new_is.clone();
        lam_xs.push(x2.clone());
        lam_xs.extend(hs.iter().cloned());
        lam_xs.extend(rest2.iter().cloned());
        let r = r.map(|b| self.m.mk_lam(&lam_xs, b));
        self.m.pop_locals(lam_xs.len());
        let body = r?;
        // Apply to ts, x, rfl..., rest.
        let mut refls = Vec::new();
        for t in &ts {
            let tt = self.infer(t, pos)?;
            let l = merr(pos, self.m.sort_level(&tt))?;
            refls.push(self.mk_app_const("Eq.refl", vec![l], vec![tt, t.clone()]));
        }
        let mut out = Expr::apps(body, ts.iter().cloned());
        out = Expr::app(out, x);
        out = Expr::apps(out, refls);
        out = Expr::apps(out, rest.iter().map(|id| Expr::fvar(*id)));
        Ok(out)
    }

    #[allow(clippy::too_many_arguments)]
    fn solve_eq(
        &mut self,
        hid: u64,
        vars: Vec<Expr>,
        orig: Vec<Expr>,
        clauses: Vec<Clause>,
        goal: Expr,
        used: &mut [bool],
        pos: Pos,
    ) -> EResult<Expr> {
        let h = Expr::fvar(hid);
        let hty = self.m.instantiate(&self.m.locals[&hid].ty.clone());
        let hw = self.whnf(&hty, pos)?;
        let (_, eargs) = hw.unfold_apps();
        let (a, b) = (self.m.instantiate(&eargs[1]), self.m.instantiate(&eargs[2]));
        let aw = nat_lit_to_ctor(&self.whnf(&a, pos)?);
        let bw = nat_lit_to_ctor(&self.whnf(&b, pos)?);
        let is_var = |e: &Expr, m: &crate::meta::Meta| matches!(e.kind(), Kind::FVar(id) if m.locals[id].val.is_none());
        // Deletion.
        if merr(pos, self.m.is_def_eq(&a, &b))? {
            self.mark_done(hid);
            return self.compile(vars, orig, clauses, goal, used, pos);
        }
        // Restate the equation in weak head normal form.
        if aw != a || bw != b {
            self.mark_done(hid);
            let ety = self.eq_ty(&aw, &bw, pos)?;
            let h2 = self.m.push_local(EQ_MARK, ety, None, BinderInfo::Default);
            let r = self.compile(vars, orig, clauses, goal, used, pos);
            let r = r.map(|t| self.m.mk_lam(std::slice::from_ref(&h2), t));
            self.m.pop_locals(1);
            return Ok(Expr::app(r?, h));
        }
        // Substitution: `a = y`, split on h.
        if is_var(&bw, &self.m) && !aw.mentions_fvar(Meta::fvar_id(&bw)) {
            let yid = Meta::fvar_id(&bw);
            let ypos = self.m.live.iter().position(|l| *l == yid);
            let hpos = self.m.live.iter().position(|l| *l == hid);
            if ypos < hpos {
                self.mark_done(hid);
                let mut vars2 = vec![h.clone()];
                vars2.extend(vars);
                let mut orig2 = vec![h.clone()];
                orig2.extend(orig);
                let clauses2 = clauses
                    .into_iter()
                    .map(|mut c| {
                        c.pats.insert(0, Pattern::Wild(pos));
                        c
                    })
                    .collect();
                return self.split(hid, 0, vars2, orig2, clauses2, goal, used, pos);
            }
        }
        // `y = b`: the symmetric equation, then substitution.
        if is_var(&aw, &self.m) && !bw.mentions_fvar(Meta::fvar_id(&aw)) {
            self.mark_done(hid);
            let ety = self.eq_ty(&b, &a, pos)?;
            let h2 = self.m.push_local(EQ_MARK, ety, None, BinderInfo::Default);
            let r = self.compile(vars, orig, clauses, goal, used, pos);
            let r = r.map(|t| self.m.mk_lam(std::slice::from_ref(&h2), t));
            self.m.pop_locals(1);
            let t = self.infer(&a, pos)?;
            let l = merr(pos, self.m.sort_level(&t))?;
            let symm = self.mk_app_const("Eq.symm", vec![l], vec![t, a, b, h]);
            return Ok(Expr::app(r?, symm));
        }
        let (ca, cb) = (self.ctor_app(&aw), self.ctor_app(&bw));
        let (Some((c1, f1)), Some((c2, f2))) = (ca, cb) else {
            return err(
                pos,
                format!(
                    "dependent elimination failed: cannot solve the index equation `{} = {}`",
                    self.show(&a),
                    self.show(&b)
                ),
            );
        };
        let ty = self.infer(&aw, pos)?;
        if c1 != c2 {
            // Conflict: the branch is impossible.
            self.mark_done(hid);
            let f = self.discriminate(&ty, &c1, None, pos)?;
            let pf = self.transport(&ty, &aw, &bw, &h, f, self.true_intro(), pos)?;
            let gl = merr(pos, self.m.sort_level(&goal))?;
            return Ok(self.mk_app_const("False.elim", vec![gl], vec![goal, pf]));
        }
        // Injection: the first field that differs.
        let mut k = None;
        for (i, (x, y)) in f1.iter().zip(&f2).enumerate() {
            if !merr(pos, self.m.is_def_eq(x, y))? {
                k = Some(i);
                break;
            }
        }
        let Some(k) = k else {
            self.mark_done(hid);
            return self.compile(vars, orig, clauses, goal, used, pos);
        };
        let fk_ty = self.infer(&f1[k], pos)?;
        let f = self.discriminate(&ty, &c1, Some((k, f1[k].clone(), fk_ty.clone())), pos)?;
        let lk = merr(pos, self.m.sort_level(&fk_ty))?;
        let refl = self.mk_app_const("Eq.refl", vec![lk], vec![fk_ty, f1[k].clone()]);
        let pf = self.transport(&ty, &aw, &bw, &h, f, refl, pos)?;
        let ety = self.eq_ty(&f1[k], &f2[k], pos)?;
        let hk = self.m.push_local(EQ_MARK, ety, None, BinderInfo::Default);
        let r = self.compile(vars, orig, clauses, goal, used, pos);
        let r = r.map(|t| self.m.mk_lam(std::slice::from_ref(&hk), t));
        self.m.pop_locals(1);
        Ok(Expr::app(r?, pf))
    }

    fn true_intro(&self) -> Expr {
        Expr::cnst("True.intro".into(), vec![])
    }

    /// `fun z => T.casesOn z ...` into `Prop`: for the constructor `c`,
    /// `True` (conflict) or `a_k = z_k` (injection of field `k`); for the
    /// others, `False` (conflict) or `True` (injection).
    fn discriminate(
        &mut self,
        ty: &Expr,
        c: &Name,
        inj: Option<(usize, Expr, Expr)>,
        pos: Pos,
    ) -> EResult<Expr> {
        let w = self.whnf(ty, pos)?;
        let (hd, args) = w.unfold_apps();
        let Kind::Const(ind, ind_ls) = hd.kind() else {
            return err(pos, "dependent elimination failed: not an inductive type");
        };
        let (ind, ind_ls) = (ind.clone(), ind_ls.to_vec());
        let d = self.st.env.get(&ind).unwrap().clone();
        let DeclKind::Inductive {
            nparams,
            nindices,
            ctors,
            ..
        } = d.kind
        else {
            return err(pos, "dependent elimination failed: not an inductive type");
        };
        let cases_on: Name = format!("{ind}.casesOn").into();
        let Some(cdecl) = self.st.env.get(&cases_on).cloned() else {
            return err(pos, format!("`{cases_on}` does not exist"));
        };
        if cdecl.lparams.len() <= ind_ls.len() {
            return err(
                pos,
                format!("dependent elimination failed: `{ind}` does not eliminate into `Type`"),
            );
        }
        let ps: Vec<Expr> = args[..nparams].to_vec();
        let js: Vec<Expr> = args[nparams..nparams + nindices].to_vec();
        let prop = Expr::sort(Level::Zero);
        // motive: fun is z => Prop
        let mut mty = d.ty.instantiate_levels(&d.lparams, &ind_ls);
        for p in &ps {
            let w = self.whnf(&mty, pos)?;
            let Kind::Pi(_, _, b) = w.kind() else {
                unreachable!()
            };
            mty = b.instantiate1(p);
        }
        let mut mxs = Vec::new();
        for _ in 0..nindices {
            let w = self.whnf(&mty, pos)?;
            let Kind::Pi(b, dom, body) = w.kind() else {
                unreachable!()
            };
            let v = self
                .m
                .push_local(&b.name, dom.clone(), None, BinderInfo::Default);
            mty = body.instantiate1(&v);
            mxs.push(v);
        }
        let zt = Expr::apps(
            Expr::cnst(ind.clone(), ind_ls.clone()),
            ps.iter().chain(mxs.iter()).cloned(),
        );
        let z = self.m.push_local("z✝", zt, None, BinderInfo::Default);
        mxs.push(z);
        let motive = self.m.mk_motive(&mxs, prop.clone());
        self.m.pop_locals(mxs.len());
        // minors
        let mut minors = Vec::new();
        for c2 in &ctors {
            let cd = self.st.env.get(c2).unwrap().clone();
            let DeclKind::Ctor { nfields, .. } = cd.kind else {
                unreachable!()
            };
            let mut cty = cd.ty.instantiate_levels(&cd.lparams, &ind_ls);
            for p in &ps {
                let w = self.whnf(&cty, pos)?;
                let Kind::Pi(_, _, b) = w.kind() else {
                    unreachable!()
                };
                cty = b.instantiate1(p);
            }
            let mut fs = Vec::new();
            for _ in 0..nfields {
                let w = self.whnf(&cty, pos)?;
                let Kind::Pi(b, dom, body) = w.kind() else {
                    unreachable!()
                };
                let f = self
                    .m
                    .push_local(&b.name, dom.clone(), None, BinderInfo::Default);
                cty = body.instantiate1(&f);
                fs.push(f);
            }
            let same = c2 == c;
            let body = match &inj {
                None => Expr::cnst(if same { "True" } else { "False" }.into(), vec![]),
                Some((k, ak, akty)) if same => {
                    let zk = fs[*k].clone();
                    let zty = self.infer(&zk, pos)?;
                    if !merr(pos, self.m.is_def_eq(&zty, akty))? {
                        self.m.pop_locals(fs.len());
                        return err(
                            pos,
                            "dependent elimination failed: the constructor's fields depend on each other (heterogeneous equality is not supported)",
                        );
                    }
                    let l = merr(pos, self.m.sort_level(akty))?;
                    self.mk_app_const("Eq", vec![l], vec![akty.clone(), ak.clone(), zk])
                }
                Some(_) => Expr::cnst("True".into(), vec![]),
            };
            let mn = self.m.mk_lam(&fs, body);
            self.m.pop_locals(fs.len());
            minors.push(mn);
        }
        let mut ls = vec![Level::succ(Level::Zero)];
        ls.extend(ind_ls.iter().cloned());
        let z = self
            .m
            .push_local("z✝", ty.clone(), None, BinderInfo::Default);
        let mut t = Expr::apps(Expr::cnst(cases_on, ls), ps);
        t = Expr::app(t, motive);
        t = Expr::apps(t, js);
        t = Expr::app(t, z.clone());
        t = Expr::apps(t, minors);
        let f = self.m.mk_lam(std::slice::from_ref(&z), t);
        self.m.pop_locals(1);
        Ok(f)
    }

    /// From `h : a = b` and `pa : f a`, a proof of `f b`.
    #[allow(clippy::too_many_arguments)]
    fn transport(
        &mut self,
        ty: &Expr,
        a: &Expr,
        b: &Expr,
        h: &Expr,
        f: Expr,
        pa: Expr,
        pos: Pos,
    ) -> EResult<Expr> {
        let l = merr(pos, self.m.sort_level(ty))?;
        let y = self
            .m
            .push_local("y✝", ty.clone(), None, BinderInfo::Default);
        let ey = self.eq_ty(a, &y, pos)?;
        let e = self.m.push_local("e✝", ey, None, BinderInfo::Default);
        let motive = self.m.mk_motive(&[y.clone(), e], Expr::app(f, y));
        self.m.pop_locals(2);
        Ok(self.mk_app_const(
            "Eq.rec",
            vec![Level::Zero, l],
            vec![ty.clone(), a.clone(), motive, pa, b.clone(), h.clone()],
        ))
    }
}
