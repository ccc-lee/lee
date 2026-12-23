//! Pattern matching: compiles `match` to a case tree of `T.casesOn`.
//!
//! A split on a local `x : T ps is` needs the indices `is` to be distinct
//! locals. The split generalizes every local that depends on `is` or `x`
//! (so hypotheses about `x`, and the `below` of structural recursion, are
//! refined in each branch), and substitutes the constructor's indices.

use crate::elab::{err, merr, EResult, Elab};
use crate::meta::nat_lit_to_ctor;
use rue_core::env::DeclKind;
use rue_core::expr::{BinderInfo, Expr, Kind};
use rue_core::level::{Level, Name};
use rue_syntax::ast::{self, Pattern, Pos};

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
        if let Some(i) = used.iter().position(|u| !u) {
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
                        transparency: rue_core::env::Transparency::Abbrev,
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
            _ => false,
        };
        let mut yes = Vec::new();
        let mut no = Vec::new();
        for cl in clauses {
            let p = cl.pats[j].clone();
            match self.classify(strip_as(&p), &ty, pos)? {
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
            _ => unreachable!(),
        };
        let lv = self.check(&lit_e, &ty)?;
        let mut vars2 = vars.clone();
        vars2.remove(j);
        let yes_e = self.compile(vars2, orig.clone(), yes, goal.clone(), used, pos)?;
        let no_e = self.compile(vars, orig, no, goal.clone(), used, pos)?;
        // `BEq (α : Type u)`: one level below the sort of `α`.
        let u = match crate::meta::simp_level(&merr(pos, self.m.sort_level(&ty))?) {
            rue_core::Level::Succ(l) => (*l).clone(),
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
        for i in &is {
            match i.kind() {
                Kind::FVar(id) if self.m.locals[id].val.is_none() && !is_ids.contains(id) => is_ids.push(*id),
                _ => {
                    return err(
                        pos,
                        format!(
                            "dependent elimination failed: the index `{}` of `{}` is not a variable (index unification arrives in M8)",
                            self.show(i),
                            self.show(&xty)
                        ),
                    )
                }
            }
        }
        for p in &ps {
            if is_ids.iter().any(|id| p.mentions_fvar(*id)) {
                return err(
                    pos,
                    "dependent elimination failed: a parameter mentions an index",
                );
            }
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
        let tail: Vec<u64> = self.m.live[start..].to_vec();
        for id in tail {
            if gen_ids.contains(&id) || rest.contains(&id) {
                continue;
            }
            let d = &self.m.locals[&id];
            let mut dep_ids = gen_ids.clone();
            dep_ids.extend(rest.iter().copied());
            let ty = self.m.instantiate(&d.ty);
            let deps = dep_ids.iter().any(|g| ty.mentions_fvar(*g))
                || d.val
                    .as_ref()
                    .map(|v| dep_ids.iter().any(|g| v.mentions_fvar(*g)))
                    .unwrap_or(false);
            if deps {
                if d.val.is_some() {
                    return err(
                        pos,
                        format!(
                            "cannot match: the let-bound `{}` depends on the matched value",
                            d.name
                        ),
                    );
                }
                rest.push(id);
            }
        }
        // Locals generalized must come after the matched ones in the context.
        for id in &is_ids {
            let pi = self.m.live.iter().position(|l| l == id);
            let px = self.m.live.iter().position(|l| *l == xid);
            if pi > px {
                return err(
                    pos,
                    "cannot match: an index is declared after the matched value",
                );
            }
        }
        let rest_fv: Vec<Expr> = rest.iter().map(|id| Expr::fvar(*id)).collect();
        let is_fv: Vec<Expr> = is_ids.iter().map(|id| Expr::fvar(*id)).collect();
        let body_ty = self.m.mk_pi(&rest_fv, goal.clone());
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
                .retain(|id| !gen_ids.contains(id) && !rest.contains(id));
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
            for r in &rest {
                let d = self.m.locals[r].clone();
                let ty = subst(&self.m.instantiate(&d.ty), &ids, &vals);
                let nr = self.m.push_local_m(&d.name, ty, None, d.info, d.mult);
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
