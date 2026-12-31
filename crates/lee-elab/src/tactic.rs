//! Tactics (M8). A goal is a hole `?m Γ` with its context; a tactic fills
//! the hole with a term that may contain new holes, the new goals. The
//! finished proof is an ordinary term, checked by the kernel like any
//! other: tactics are not trusted.

use crate::elab::{err, merr, EResult, Elab, ElabError};
use crate::meta::{nat_lit_to_ctor, MOrigin, Meta};
use lee_core::env::DeclKind;
use lee_core::expr::{BinderInfo, Expr, Kind};
use lee_core::level::{Level, Name};
use lee_syntax::ast::{self, Arg, ExprKind, Pattern, Pos, RPat, TacAlt, Tactic, TacticKind};
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct Goal {
    pub hole: Expr,
    pub ty: Expr,
    pub live: Vec<u64>,
    pub scope: Vec<(String, Expr)>,
}

fn ident(n: &str, pos: Pos) -> ast::Expr {
    ast::Expr {
        pos,
        kind: ast::ExprKind::Ident(n.to_string(), None),
    }
}

impl<'a> Elab<'a> {
    /// `f a₁ … aₙ`, solving universe levels by unifying each argument's type.
    pub fn app_infer(
        &mut self,
        f: Expr,
        fty: Expr,
        args: &[Expr],
        pos: Pos,
    ) -> EResult<(Expr, Expr)> {
        let mut v = f;
        let mut t = fty;
        for a in args {
            let w = self.whnf(&t, pos)?;
            let Kind::Pi(_, d, body) = w.kind() else {
                return err(pos, "internal: too many arguments");
            };
            let at = self.infer(a, pos)?;
            if !self.defeq(d, &at, pos)? {
                return err(
                    pos,
                    format!("internal: `{}` is not `{}`", self.show(&at), self.show(d)),
                );
            }
            v = Expr::app(v, a.clone());
            t = body.instantiate1(a);
        }
        Ok((v, t))
    }

    /// A recursive call in a well-founded definition.
    pub fn wf_call(&mut self, w: &crate::elab::WfRec, args: &[Expr], pos: Pos) -> EResult<Expr> {
        if args.len() != w.nargs {
            return err(
                pos,
                "a well-founded recursive call must give all the arguments",
            );
        }
        let nat = Expr::cnst("Nat".into(), vec![]);
        let m2 = crate::meta::beta(&w.mlam, args);
        let Some(h) = self.lookup_local("h✝wf") else {
            return err(pos, "internal: no measure equation in scope");
        };
        let hty = self
            .m
            .instantiate(&self.m.locals[&Meta::fvar_id(&h)].ty.clone());
        let (_, hargs) = hty.unfold_apps();
        let (cur, kv) = (hargs[1].clone(), hargs[2].clone());
        let lt = |a: &Expr, b: &Expr| {
            Expr::apps(
                Expr::cnst("LT.lt".into(), vec![Level::Zero]),
                [
                    nat.clone(),
                    Expr::cnst("instLTNat".into(), vec![]),
                    a.clone(),
                    b.clone(),
                ],
            )
        };
        let goal_ty = lt(&m2, &cur);
        // The goal's context leaves out the machinery: `k`, `ih`, `f` and the equation.
        let mut hidden = vec![Meta::fvar_id(&h), Meta::fvar_id(&w.ih)];
        if let Kind::FVar(k) = kv.kind() {
            hidden.push(*k);
        }
        if let Some(r) = &self.rec {
            hidden.push(r.frec);
        }
        let saved_live = self.m.live.clone();
        self.m.live.retain(|i| !hidden.contains(i));
        let g = self.new_goal(goal_ty);
        self.m.live = saved_live;
        self.wf_pending.push((g.clone(), w.decreasing.clone(), pos));
        let x = self
            .m
            .push_local("x✝", nat.clone(), None, BinderInfo::Default);
        let motive = self.m.mk_lam(std::slice::from_ref(&x), lt(&m2, &x));
        self.m.pop_locals(1);
        let pf = Expr::apps(
            Expr::cnst("Eq.subst".into(), vec![Level::succ(Level::Zero)]),
            [nat.clone(), motive, cur, kv, h, g.hole],
        );
        let refl = Expr::apps(
            Expr::cnst("Eq.refl".into(), vec![Level::succ(Level::Zero)]),
            [nat, m2.clone()],
        );
        let mut v = Expr::apps(w.ih.clone(), [m2, pf]);
        v = Expr::apps(v, args.iter().cloned());
        Ok(Expr::app(v, refl))
    }

    /// Proves the termination goals that `body` still contains.
    pub fn prove_wf_goals(&mut self, body: &Expr) -> EResult<()> {
        let pending = std::mem::take(&mut self.wf_pending);
        let saved = (self.m.live.clone(), self.scope.clone());
        for (g, tacs, pos) in pending {
            let hole = self.m.instantiate(&g.hole);
            let Kind::MVar(id) = hole.head().kind() else {
                continue;
            };
            if !mentions_mvar(body, *id) {
                continue;
            }
            let default = || {
                let t = |kind| Tactic { kind, pos };
                let lt_succ = ast::Expr {
                    pos,
                    kind: ast::ExprKind::App(
                        Box::new(ident("Nat.lt_succ_self", pos)),
                        vec![ast::Arg::Pos(ast::Expr {
                            pos,
                            kind: ast::ExprKind::Hole,
                        })],
                    ),
                };
                vec![t(TacticKind::First(vec![
                    vec![t(TacticKind::Assumption)],
                    vec![t(TacticKind::Exact(lt_succ))],
                    vec![t(TacticKind::Decide)],
                    vec![t(TacticKind::Omega)],
                ]))]
            };
            let given = tacs.is_some();
            let tacs = tacs.unwrap_or_else(default);
            let mut goals = vec![Goal {
                ty: self.m.instantiate(&g.ty),
                ..g.clone()
            }];
            let r = self.run_tacs(&tacs, &mut goals);
            let shown = self.show_goal(&g);
            match r {
                Ok(()) if goals.is_empty() => {}
                Ok(()) => {
                    self.m.live = saved.0;
                    self.scope = saved.1;
                    return err(
                        pos,
                        format!(
                            "failed to prove termination: unsolved goals\n{}",
                            self.show_goals(&goals)
                        ),
                    );
                }
                Err(e) => {
                    self.m.live = saved.0;
                    self.scope = saved.1;
                    let hint = if given {
                        e.msg
                    } else {
                        "give a proof with `decreasing_by`".to_string()
                    };
                    return err(
                        pos,
                        format!("failed to prove termination:\n{shown}\n({hint})"),
                    );
                }
            }
        }
        self.m.live = saved.0;
        self.scope = saved.1;
        Ok(())
    }

    pub fn elab_by(
        &mut self,
        tacs: &[Tactic],
        expected: Option<&Expr>,
        pos: Pos,
    ) -> EResult<(Expr, Expr)> {
        let Some(exp) = expected else {
            return err(pos, "`by` needs a known expected type");
        };
        let mut exp = self.m.instantiate(exp);
        if self.m.first_unassigned(&exp).is_some() {
            // The goal's numerals get their default type (`Nat`) first, as
            // in Lean: `show 1 + 1 = 2 by decide`.
            self.default_let_numerals(&exp)?;
            exp = self.m.instantiate(&exp);
        }
        let hole = self.m.new_mvar(exp.clone(), MOrigin::Natural);
        // Inside a term, with holes in the goal: after the rest of the term.
        if self.term_depth > 1 && self.m.first_unassigned(&exp).is_some() {
            self.pending_by.push(crate::elab::PendingBy {
                hole: hole.clone(),
                ty: exp.clone(),
                tacs: tacs.to_vec(),
                live: self.m.live.clone(),
                scope: self.scope.clone(),
                pos,
            });
            return Ok((hole, exp));
        }
        let saved = (self.m.live.clone(), self.scope.clone());
        let mut goals = vec![Goal {
            hole: hole.clone(),
            ty: exp.clone(),
            live: self.m.live.clone(),
            scope: self.scope.clone(),
        }];
        let r = self.run_tacs(tacs, &mut goals);
        self.m.live = saved.0;
        self.scope = saved.1;
        r?;
        if !goals.is_empty() {
            return err(pos, format!("unsolved goals\n{}", self.show_goals(&goals)));
        }
        Ok((self.m.instantiate(&hole), exp))
    }

    pub fn show_goals(&mut self, goals: &[Goal]) -> String {
        let mut out = Vec::new();
        for g in goals {
            out.push(self.show_goal(g));
        }
        out.join("\n\n")
    }

    pub fn show_goal(&mut self, g: &Goal) -> String {
        let mut names: Vec<(u64, String)> = Vec::new();
        for id in &g.live {
            let fv = Expr::fvar(*id);
            let named = g
                .scope
                .iter()
                .rev()
                .find(|(_, v)| *v == fv)
                .map(|(n, _)| n.clone());
            let n = match named {
                Some(n) => n,
                None => {
                    let n = self.m.locals[id].name.to_string();
                    if n.ends_with('✝') {
                        n
                    } else {
                        format!("{n}✝")
                    }
                }
            };
            names.push((*id, n));
        }
        let mut pp = crate::pretty::Pretty::new(&self.m, &self.st.env);
        pp.names = names.clone();
        let mut s = String::new();
        for (id, n) in &names {
            let ty = self.m.locals[id].ty.clone();
            s.push_str(&format!("{n} : {}\n", pp.show(&ty)));
        }
        s.push_str(&format!("⊢ {}", pp.show(&g.ty)));
        s
    }

    /// A term in surface syntax, for tactic messages.
    pub fn pp(&self, e: &Expr) -> String {
        let mut names = Vec::new();
        for (n, v) in &self.scope {
            if let Kind::FVar(id) = v.kind() {
                names.push((*id, n.clone()));
            }
        }
        let mut pp = crate::pretty::Pretty::new(&self.m, &self.st.env);
        pp.names = names;
        pp.show(e)
    }

    fn enter(&mut self, g: &Goal) {
        self.m.live = g.live.clone();
        self.scope = g.scope.clone();
    }

    /// A new goal of type `ty` in the current context.
    pub fn new_goal(&mut self, ty: Expr) -> Goal {
        let hole = self.m.new_mvar(ty.clone(), MOrigin::Natural);
        Goal {
            hole,
            ty,
            live: self.m.live.clone(),
            scope: self.scope.clone(),
        }
    }

    fn close(&mut self, g: &Goal, v: &Expr, pos: Pos) -> EResult<()> {
        if !self.defeq(&g.hole, v, pos)? {
            return err(pos, "internal: the tactic's term does not fit its goal");
        }
        Ok(())
    }

    /// Instantiated, with `(fun x => b) a` reduced at the head.
    fn clean(&self, e: &Expr) -> Expr {
        let e = self.m.instantiate(e);
        head_beta(&e)
    }

    fn goal_ty(&self, g: &Goal) -> Expr {
        self.clean(&g.ty)
    }

    pub fn run_tacs(&mut self, tacs: &[Tactic], goals: &mut Vec<Goal>) -> EResult<()> {
        for t in tacs {
            self.run_tac(t, goals)?;
        }
        Ok(())
    }

    fn main_goal(&mut self, goals: &mut Vec<Goal>, pos: Pos) -> EResult<Goal> {
        if goals.is_empty() {
            return err(pos, "no goals left");
        }
        Ok(goals.remove(0))
    }

    fn run_tac(&mut self, t: &Tactic, goals: &mut Vec<Goal>) -> EResult<()> {
        let logging = self.st.goal_log.borrow().is_some() && self.st.importing.is_empty();
        let shown = |s: &mut Self, goals: &Vec<Goal>| {
            if goals.is_empty() {
                "no goals".to_string()
            } else {
                s.show_goals(goals)
            }
        };
        if logging {
            let g = shown(self, goals);
            if let Some(log) = self.st.goal_log.borrow_mut().as_mut() {
                log.push((t.pos, g));
            }
        }
        let r = self.run_tac_inner(t, goals);
        if logging && r.is_ok() {
            let g = shown(self, goals);
            self.st.after_log.borrow_mut().push((t.pos, g));
        }
        r
    }

    fn run_tac_inner(&mut self, t: &Tactic, goals: &mut Vec<Goal>) -> EResult<()> {
        let pos = t.pos;
        if matches!(t.kind, TacticKind::TraceState) {
            if self.st.importing.is_empty() {
                let text = if goals.is_empty() {
                    "no goals".to_string()
                } else {
                    self.show_goals(goals)
                };
                let file = self.st.file.clone();
                self.st.trace_out.borrow_mut().push(format!(
                    "{file}:{}:{}: trace_state\n{text}",
                    pos.line, pos.col
                ));
            }
            return Ok(());
        }
        match &t.kind {
            TacticKind::Focus(ts) => {
                let g = self.main_goal(goals, pos)?;
                let mut sub = vec![g];
                self.run_tacs(ts, &mut sub)?;
                if !sub.is_empty() {
                    return err(pos, format!("unsolved goals\n{}", self.show_goals(&sub)));
                }
                Ok(())
            }
            TacticKind::Paren(ts) => self.run_tacs(ts, goals),
            TacticKind::Then(a, b) => {
                let g = self.main_goal(goals, pos)?;
                let mut sub = vec![g];
                self.run_tac(a, &mut sub)?;
                let mut out = Vec::new();
                for g in sub {
                    let mut s = vec![g];
                    self.run_tac(b, &mut s)?;
                    out.extend(s);
                }
                goals.splice(0..0, out);
                Ok(())
            }
            TacticKind::First(alts) => {
                let mut last = None;
                for alt in alts {
                    let mk = self.m.mark();
                    let (pi0, pb0) = (self.pending_inst.len(), self.pending_by.len());
                    let saved = goals.clone();
                    match self.run_tacs(alt, goals) {
                        Ok(()) => return Ok(()),
                        Err(e) => {
                            // Also what the failed branch left to solve
                            // later (leemath #29).
                            self.m.rollback(mk);
                            self.pending_inst.truncate(pi0);
                            self.pending_by.truncate(pb0);
                            *goals = saved;
                            last = Some(e);
                        }
                    }
                }
                Err(last.unwrap())
            }
            TacticKind::AtAll(at_h, at_goal) => {
                let g = self.main_goal(goals, pos)?;
                self.enter(&g);
                let mut names = Vec::new();
                // `rw [h] at *` leaves `h` itself alone, as Lean does (it
                // would become `a = a` and rewrite nothing after it).
                let rules: Vec<String> = match &at_h.kind {
                    TacticKind::Rw(rs, _) => rs
                        .iter()
                        .filter_map(|r| match &r.e.kind {
                            ast::ExprKind::Ident(n, _) => Some(n.clone()),
                            _ => None,
                        })
                        .collect(),
                    _ => Vec::new(),
                };
                for (n, x) in g.scope.clone() {
                    if n.contains('✝') || rules.contains(&n) {
                        continue;
                    }
                    // Hypotheses only: their types are propositions.
                    let ty = self.infer(&x, pos)?;
                    let s = self.infer(&ty, pos)?;
                    let s = self.whnf(&s, pos)?;
                    if matches!(s.kind(), Kind::Sort(l) if *l == Level::Zero) {
                        names.push(n);
                    }
                }
                let mut ts = Vec::new();
                for n in names {
                    ts.push(Tactic {
                        kind: TacticKind::Try(vec![Tactic {
                            kind: at_h.kind.at_loc(&n),
                            pos,
                        }]),
                        pos,
                    });
                }
                ts.push(Tactic {
                    kind: TacticKind::Try(vec![(**at_goal).clone()]),
                    pos,
                });
                goals.insert(0, g);
                let before = self.show_goals(goals);
                self.run_tacs(&ts, goals)?;
                if goals.is_empty() || self.show_goals(goals) != before {
                    Ok(())
                } else {
                    err(pos, "no progress at any location")
                }
            }
            TacticKind::Try(ts) => {
                let mk = self.m.mark();
                let (pi0, pb0) = (self.pending_inst.len(), self.pending_by.len());
                let saved = goals.clone();
                if self.run_tacs(ts, goals).is_err() {
                    self.m.rollback(mk);
                    self.pending_inst.truncate(pi0);
                    self.pending_by.truncate(pb0);
                    *goals = saved;
                }
                Ok(())
            }
            TacticKind::Repeat(ts) => {
                // On the main goal, then on each goal it produced.
                let Some(g) = goals.first().cloned() else {
                    return Ok(());
                };
                goals.remove(0);
                let mut todo = vec![(g, 0usize)];
                let mut done = Vec::new();
                while let Some((g, depth)) = todo.pop() {
                    if depth > 64 {
                        done.push(g);
                        continue;
                    }
                    let mk = self.m.mark();
                    let (pi0, pb0) = (self.pending_inst.len(), self.pending_by.len());
                    let mut s = vec![g.clone()];
                    match self.run_tacs(ts, &mut s) {
                        Ok(()) => {
                            for h in s.into_iter().rev() {
                                todo.push((h, depth + 1));
                            }
                        }
                        Err(_) => {
                            self.m.rollback(mk);
                            self.pending_inst.truncate(pi0);
                            self.pending_by.truncate(pb0);
                            done.push(g);
                        }
                    }
                }
                goals.splice(0..0, done);
                Ok(())
            }
            TacticKind::AllGoals(ts) => {
                let gs = std::mem::take(goals);
                for g in gs {
                    let mut s = vec![g];
                    self.run_tacs(ts, &mut s)?;
                    goals.extend(s);
                }
                Ok(())
            }
            TacticKind::Skip => Ok(()),
            TacticKind::Fail(msg) => err(pos, msg.clone()),
            TacticKind::Next(names, ts) => {
                let mut g = self.main_goal(goals, pos)?;
                self.rename_inaccessible(&mut g, names);
                let mut sub = vec![g];
                self.run_tacs(ts, &mut sub)?;
                if !sub.is_empty() {
                    return err(pos, format!("unsolved goals\n{}", self.show_goals(&sub)));
                }
                Ok(())
            }
            _ => {
                let g = self.main_goal(goals, pos)?;
                self.enter(&g);
                match self.run_one(t, &g) {
                    Ok(new) => {
                        goals.splice(0..0, new);
                        Ok(())
                    }
                    Err(mut e) => {
                        if !e.msg.contains("⊢") {
                            e.msg = format!("{}\n{}", e.msg, self.show_goal(&g));
                        }
                        Err(e)
                    }
                }
            }
        }
    }

    /// The last inaccessible locals of the goal get `names`.
    fn rename_inaccessible(&mut self, g: &mut Goal, names: &[String]) {
        let inacc: Vec<u64> = g
            .live
            .iter()
            .copied()
            .filter(|id| !g.scope.iter().any(|(_, v)| *v == Expr::fvar(*id)))
            .collect();
        let k = names.len().min(inacc.len());
        let start = inacc.len() - k;
        for (n, id) in names[names.len() - k..].iter().zip(&inacc[start..]) {
            if n != "_" {
                g.scope.push((n.clone(), Expr::fvar(*id)));
            }
        }
    }

    fn run_one(&mut self, t: &Tactic, g: &Goal) -> EResult<Vec<Goal>> {
        let pos = t.pos;
        match &t.kind {
            TacticKind::Intro(names) => {
                let names = if names.is_empty() {
                    vec![String::new()]
                } else {
                    names.clone()
                };
                let mut cur = g.clone();
                for n in &names {
                    cur = self.intro1(&cur, Some(n), pos)?;
                }
                Ok(vec![cur])
            }
            TacticKind::Intros => {
                let mut cur = g.clone();
                loop {
                    let ty = self.goal_ty(&cur);
                    let w = self.whnf(&ty, pos)?;
                    if !matches!(w.kind(), Kind::Pi(..)) {
                        break;
                    }
                    cur = self.intro1(&cur, None, pos)?;
                }
                Ok(vec![cur])
            }
            TacticKind::RunTac(e) => self.tac_run(g, e, pos),
            TacticKind::SatDecide => self.tac_sat_decide(g, pos).map(|_| vec![]),
            TacticKind::BoolDecide => self.tac_bool_decide(g, pos).map(|_| vec![]),
            TacticKind::BvDecide => self.tac_bv_decide(g, pos).map(|_| vec![]),
            TacticKind::Smt => self.tac_smt(g, pos).map(|_| vec![]),
            TacticKind::Exact(e) => {
                let ty = self.goal_ty(g);
                let v = self.check(e, &ty)?;
                self.synthesize(false)?;
                let v = self.m.instantiate(&v);
                if self.m.first_unassigned(&v).is_some() {
                    self.synthesize(true)?;
                }
                self.close(g, &v, pos)?;
                Ok(vec![])
            }
            TacticKind::Refine(e) => {
                let ty = self.goal_ty(g);
                let saved = self.tac_holes.replace(Vec::new());
                let r = self.check(e, &ty);
                let holes = std::mem::replace(&mut self.tac_holes, saved).unwrap_or_default();
                let v = r?;
                self.synthesize(false)?;
                self.close(g, &v, pos)?;
                Ok(self.open_goals(holes.into_iter().map(|(_, g)| g).collect()))
            }
            TacticKind::Apply(e) => {
                // `?_` in the term become goals too (as with `refine`).
                let saved = self.tac_holes.replace(Vec::new());
                let r = self.elab(e, None);
                let named = std::mem::replace(&mut self.tac_holes, saved).unwrap_or_default();
                let (f, fty) = r?;
                self.synthesize(false)?;
                let mut goals = self.apply_term(g, f.clone(), fty, pos)?;
                let named: Vec<Goal> = named.into_iter().map(|(_, g)| g).collect();
                let named = self.open_goals(named);
                let mut goals = {
                    let mut v = named;
                    v.append(&mut goals);
                    v
                };
                // A `_` that `apply` did not solve is a new goal, as in Lean.
                let f = self.m.instantiate(&f);
                let mut seen = Vec::new();
                let mut holes = Vec::new();
                self.user_holes(&f, &mut seen, &mut holes);
                for h in holes {
                    let ty = self.infer(&h, pos)?;
                    let ty = self.clean(&ty);
                    goals.push(Goal {
                        hole: h,
                        ty,
                        live: self.m.live.clone(),
                        scope: self.scope.clone(),
                    });
                }
                Ok(goals)
            }
            TacticKind::TraceState => Ok(vec![g.clone()]),
            TacticKind::Rfl => self.tac_rfl(g, pos).map(|_| vec![]),
            TacticKind::Assumption => self.tac_assumption(g, pos).map(|_| vec![]),
            TacticKind::Cc => self.tac_cc(g, pos).map(|_| vec![]),
            TacticKind::Constructor => self.tac_constructor(g, None, pos),
            TacticKind::Left => self.tac_constructor(g, Some(0), pos),
            TacticKind::Right => self.tac_constructor(g, Some(1), pos),
            TacticKind::ByCases(name, e) => {
                let h = name.clone().unwrap_or_else(|| "h".into());
                self.tac_dite(g, e.clone(), &h, None, pos)
            }
            TacticKind::Split => {
                let ty = self.goal_ty(g);
                let Some((dep, c, inst)) = find_ite(&ty) else {
                    return err(
                        pos,
                        format!("`split`: no `if` in the goal\n{}", self.show_goal(g)),
                    );
                };
                // Name the condition so the `dite` below can refer to it.
                let cname = "c✝split".to_string();
                self.enter(g);
                self.scope.push((cname.clone(), c));
                // The `if`'s own instance (it may be classical).
                let iname = "i✝split".to_string();
                if inst.is_closed() {
                    self.scope.push((iname.clone(), inst));
                    self.split_inst = Some(iname);
                }
                let cond = ast::Expr {
                    pos,
                    kind: ExprKind::Ident(cname, None),
                };
                let r = self.tac_dite(g, cond, "h", Some(dep), pos);
                self.split_inst = None;
                self.scope.retain(|(n, _)| n != "c✝split" && n != "i✝split");
                // Other `if`s on the same condition, as Lean's `split`.
                let mut out = Vec::new();
                for mut ng in r? {
                    if self.st.resolve_global("ite_of_pos").is_some() {
                        for _ in 0..8 {
                            let mut done = true;
                            for f in ["ite_of_pos", "ite_of_neg"] {
                                self.enter(&ng);
                                let mk = self.m.mark();
                                let rule = ast::RwRule {
                                    rev: false,
                                    e: ast::Expr {
                                        pos,
                                        kind: ExprKind::App(
                                            Box::new(ident(f, pos)),
                                            vec![ast::Arg::Pos(ident("h", pos))],
                                        ),
                                    },
                                };
                                match self.rewrite(&ng, &rule, None, pos) {
                                    Ok(Some(n)) => {
                                        ng = n;
                                        done = false;
                                    }
                                    _ => self.m.rollback(mk),
                                }
                            }
                            if done {
                                break;
                            }
                        }
                    }
                    out.push(ng);
                }
                Ok(out)
            }
            TacticKind::Exfalso => {
                let (f, fty) = self.const_term(&"False.elim".into(), None, pos)?;
                self.apply_term(g, f, fty, pos)
            }
            TacticKind::Trivial => {
                for k in 0..4 {
                    let mk = self.m.mark();
                    let r = match k {
                        0 => self.tac_rfl(g, pos),
                        1 => {
                            let ty = self.goal_ty(g);
                            let w = self.whnf(&ty, pos)?;
                            if w.const_name().map(|n| &**n) == Some("True") {
                                self.close(g, &Expr::cnst("True.intro".into(), vec![]), pos)
                            } else {
                                err(pos, "not True")
                            }
                        }
                        2 => self.tac_assumption(g, pos),
                        _ => self.tac_decide(g, pos),
                    };
                    if r.is_ok() {
                        return Ok(vec![]);
                    }
                    self.m.rollback(mk);
                }
                err(pos, "trivial failed")
            }
            TacticKind::Decide => self.tac_decide(g, pos).map(|_| vec![]),
            TacticKind::Contradiction => self.tac_contradiction(g, pos).map(|_| vec![]),
            TacticKind::Exists(es) => {
                let mut cur = vec![g.clone()];
                for e in es {
                    let g = cur.remove(0);
                    self.enter(&g);
                    let app = ast::Expr {
                        pos,
                        kind: ast::ExprKind::App(
                            Box::new(ident("Exists.intro", pos)),
                            vec![ast::Arg::Pos(e.clone())],
                        ),
                    };
                    let (f, fty) = self.elab(&app, None)?;
                    let mut new = self.apply_term(&g, f, fty, pos)?;
                    new.extend(cur);
                    cur = new;
                }
                // Close what `rfl` or `True.intro` closes.
                let mut out = Vec::new();
                for g in cur {
                    self.enter(&g);
                    let mk = self.m.mark();
                    if self.tac_rfl(&g, pos).is_err() {
                        self.m.rollback(mk);
                        out.push(g);
                    }
                }
                Ok(out)
            }
            TacticKind::Cases(e, alts) => self.tac_cases(g, e, alts, pos),
            TacticKind::Obtain(p, e) => self.tac_obtain(g, p, e, pos),
            TacticKind::Induction(x, alts) => self.tac_induction(g, x, alts, pos),
            TacticKind::Rw(rules, at) => {
                let mut cur = g.clone();
                self.rw_side.clear();
                for r in rules {
                    self.enter(&cur);
                    match self.rewrite(&cur, r, at.as_deref(), pos)? {
                        Some(n) => cur = n,
                        None => return Ok(std::mem::take(&mut self.rw_side)),
                    }
                }
                let side = std::mem::take(&mut self.rw_side);
                // Like Lean, only a goal that is literally `=` or `↔`.
                let ty = self.goal_ty(&cur);
                let literal_eq = matches!(
                    ty.head().const_name().map(|n| &**n),
                    Some("Eq") | Some("Iff")
                );
                if at.is_none() && literal_eq {
                    self.enter(&cur);
                    let mk = self.m.mark();
                    // As Lean (v2.0): `rfl` at reducible transparency, so
                    // only abbreviations and instances unfold and nothing is
                    // computed (`3 + 1 - 1 = 3` stays a goal).
                    let saved = self.m.fuel_left();
                    self.m.set_fuel(saved.min(RW_RFL_BUDGET));
                    let red = std::mem::replace(&mut self.m.reducible_only, true);
                    let ok = self.tac_rfl(&cur, pos).is_ok();
                    self.m.reducible_only = red;
                    let used = saved.min(RW_RFL_BUDGET) - self.m.fuel_left();
                    self.m.set_fuel(saved - used);
                    if ok {
                        return Ok(side);
                    }
                    self.m.rollback(mk);
                    // Porting to v2.0: `LEE_FIXRW=<file>` lists the `rw`s
                    // whose goal v1's closing `rfl` (any transparency, a
                    // budget of steps) closed, and still closes them.
                    let in_lib = {
                        let f = format!("/{}", self.st.file);
                        [
                            "/lib/Std/",
                            "/lib/core/",
                            "/lib/Models/",
                            "/lib/Os/",
                            "/lib/Lean/",
                        ]
                        .iter()
                        .any(|d| f.contains(d))
                    };
                    if let Some(out) = std::env::var_os("LEE_FIXRW").filter(|_| !in_lib) {
                        let saved = self.m.fuel_left();
                        self.m.set_fuel(saved.min(RW_RFL_BUDGET));
                        let ok = self.tac_rfl(&cur, pos).is_ok();
                        let used = saved.min(RW_RFL_BUDGET) - self.m.fuel_left();
                        self.m.set_fuel(saved - used);
                        if ok {
                            use std::io::Write;
                            if let Ok(mut f) = std::fs::OpenOptions::new()
                                .create(true)
                                .append(true)
                                .open(out)
                            {
                                let _ = writeln!(f, "{}\t{}\t{}", self.st.file, pos.line, pos.col);
                            }
                            return Ok(side);
                        }
                        self.m.rollback(mk);
                    }
                }
                let mut out = vec![cur];
                out.extend(side);
                Ok(out)
            }
            TacticKind::Simp { only, rules, at } => {
                self.tac_simp(g, *only, rules, at.as_deref(), pos)
            }
            TacticKind::Unfold(names, at) => {
                let mut cur = g.clone();
                for n in names {
                    self.enter(&cur);
                    cur = self.unfold_in(&cur, n, at.as_deref(), pos)?;
                }
                Ok(vec![cur])
            }
            TacticKind::Have(n, ty, e) => {
                let (v, t) = match ty {
                    Some(ty) => {
                        let t = self.elab_type(ty)?;
                        (self.check(e, &t)?, t)
                    }
                    None => self.elab(e, None)?,
                };
                self.synthesize(false)?;
                let t = self.m.instantiate(&t);
                let name = n.clone().unwrap_or_else(|| "this".into());
                let x = self.push_scope_local(&name, t, None, BinderInfo::Default);
                let gty = self.goal_ty(g);
                let new = self.new_goal(gty);
                let lam = self.m.mk_lam(std::slice::from_ref(&x), new.hole.clone());
                self.close(g, &Expr::app(lam, v), pos)?;
                Ok(vec![new])
            }
            TacticKind::Specialize(e) => {
                let mut h = e;
                while let ast::ExprKind::App(f, _) = &h.kind {
                    h = f;
                }
                let ast::ExprKind::Ident(n, _) = &h.kind else {
                    return err(pos, "`specialize` needs a hypothesis applied to arguments");
                };
                let t = Tactic {
                    kind: TacticKind::Have(Some(n.clone()), None, e.clone()),
                    pos,
                };
                self.run_one(&t, g)
            }
            TacticKind::Show(ty) => {
                let t = self.elab_type(ty)?;
                let gty = self.goal_ty(g);
                if !self.defeq(&t, &gty, pos)? {
                    return err(pos, format!("`show`: `{}` is not the goal", self.show(&t)));
                }
                let t = self.m.instantiate(&t);
                let new = self.new_goal(t);
                self.close(g, &new.hole.clone(), pos)?;
                Ok(vec![new])
            }
            TacticKind::Subst(h) => {
                // `subst x` for a variable `x`: the hypothesis `x = e` or
                // `e = x`, as in Lean.
                self.enter(g);
                let mut h = h.clone();
                let mut named_var: Option<u64> = None;
                if let Some(x) = self.lookup_hyp(&h) {
                    let id = Meta::fvar_id(&x);
                    let ty = self.m.instantiate(&self.m.locals[&id].ty.clone());
                    let ty = self.m.whnf(&ty).unwrap_or(ty);
                    let (hd, _) = ty.unfold_apps();
                    if hd.const_name().map(|n| &**n) != Some("Eq") {
                        named_var = Some(id);
                        let mut found = None;
                        for (n, e) in self.scope.clone().iter().rev() {
                            let Kind::FVar(eid) = e.kind() else { continue };
                            let Some(l) = self.m.locals.get(eid) else {
                                continue;
                            };
                            let t = self.m.instantiate(&l.ty.clone());
                            let (th, targs) = t.unfold_apps();
                            if th.const_name().map(|n| &**n) == Some("Eq")
                                && targs.len() == 3
                                && (targs[1] == x || targs[2] == x)
                            {
                                found = Some(n.clone());
                                break;
                            }
                        }
                        match found {
                            Some(n) => h = n,
                            None => {
                                return err(
                                    pos,
                                    format!("`subst`: no hypothesis `{h} = e` or `e = {h}`"),
                                )
                            }
                        }
                    }
                }
                // As Lean: revert what mentions `x`, rewrite, reintroduce;
                // the term `e` stays as written.
                self.enter(g);
                if let Some(hx) = self.lookup_hyp(&h) {
                    let hid = Meta::fvar_id(&hx);
                    let ty = self.m.instantiate(&self.m.locals[&hid].ty.clone());
                    let ty = self.m.whnf(&ty).unwrap_or(ty);
                    let (th, targs) = ty.unfold_apps();
                    let var_side = if th.const_name().map(|n| &**n) == Some("Eq")
                        && targs.len() == 3
                    {
                        // `a = b`: `b` if it is a variable, else `a` (as Lean).
                        // `subst x`: `x` itself.
                        match (targs[1].kind(), targs[2].kind()) {
                            (Kind::FVar(a), _) if named_var == Some(*a) => Some((*a, false)),
                            (_, Kind::FVar(b)) if named_var == Some(*b) => Some((*b, true)),
                            _ if named_var.is_some() => None,
                            (_, Kind::FVar(b)) if !targs[1].mentions_fvar(*b) => Some((*b, true)),
                            (Kind::FVar(a), _) if !targs[2].mentions_fvar(*a) => Some((*a, false)),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some((xid, rev)) = var_side {
                        let name_of = |s: &Self, id: u64| {
                            s.scope
                                .iter()
                                .rev()
                                .find(|(_, e)| matches!(e.kind(), Kind::FVar(i) if *i == id))
                                .map(|(n, _)| n.clone())
                        };
                        let xname = name_of(self, xid);
                        let mut deps = Vec::new();
                        let mut ok = xname.is_some() && self.m.locals[&xid].val.is_none();
                        for id in g.live.clone() {
                            if id == xid || id == hid {
                                continue;
                            }
                            let t = self.m.instantiate(&self.m.locals[&id].ty.clone());
                            if t.mentions_fvar(xid) {
                                match name_of(self, id) {
                                    Some(n) if !n.contains('✝') => deps.push(n),
                                    _ => ok = false,
                                }
                            }
                        }
                        if ok {
                            let mk = self.m.mark();
                            let t = |kind| Tactic { kind, pos };
                            let mut goals = vec![g.clone()];
                            let mut r = Ok(());
                            if !deps.is_empty() {
                                r = self
                                    .run_tacs(&[t(TacticKind::Revert(deps.clone()))], &mut goals);
                            }
                            // `rewrite` itself, not `rw`: no closing `rfl`.
                            if r.is_ok() && goals.len() == 1 {
                                let cur = goals[0].clone();
                                self.enter(&cur);
                                let rule = ast::RwRule {
                                    rev,
                                    e: ident(&h, pos),
                                };
                                self.rw_side.clear();
                                r = match self.rewrite(&cur, &rule, None, pos) {
                                    Ok(Some(n)) if self.rw_side.is_empty() => {
                                        goals = vec![n];
                                        Ok(())
                                    }
                                    Ok(_) => err(pos, "subst".to_string()),
                                    Err(e) => Err(e),
                                };
                            }
                            if r.is_ok() && goals.len() == 1 {
                                let mut more = Vec::new();
                                if !deps.is_empty() {
                                    more.push(t(TacticKind::Intro(deps.clone())));
                                }
                                more.push(t(TacticKind::Clear(vec![
                                    h.clone(),
                                    xname.clone().unwrap(),
                                ])));
                                r = self.run_tacs(&more, &mut goals);
                            }
                            if r.is_ok() && goals.len() == 1 {
                                return Ok(goals);
                            }
                            self.m.rollback(mk);
                            self.enter(g);
                        }
                    }
                }
                let m = ast::Expr {
                    pos,
                    kind: ast::ExprKind::Match(
                        vec![ident(&h, pos)],
                        None,
                        vec![ast::Arm {
                            pats: vec![Pattern::Var("rfl".into(), pos)],
                            rhs: ast::Expr {
                                pos,
                                kind: ast::ExprKind::TacHole(0),
                            },
                            pos,
                        }],
                    ),
                };
                self.match_goals(g, &m, pos)
                    .map(|v| v.into_iter().map(|(_, g)| g).collect())
            }
            TacticKind::Generalize(h, e, x, at) => {
                self.tac_generalize(g, h.as_deref(), e, x, at, pos)
            }
            TacticKind::Revert(names) => {
                let mut cur = g.clone();
                for n in names.iter().rev() {
                    self.enter(&cur);
                    cur = self.revert1(&cur, n, pos)?;
                }
                Ok(vec![cur])
            }
            TacticKind::Clear(names) => {
                let mut cur = g.clone();
                for n in names {
                    self.enter(&cur);
                    let Some(x) = self.lookup_hyp(n) else {
                        return err(pos, format!("unknown hypothesis `{n}`"));
                    };
                    let id = Meta::fvar_id(&x);
                    let gty = self.goal_ty(&cur);
                    let used = gty.mentions_fvar(id)
                        || cur.live.iter().any(|l| {
                            *l != id && self.m.instantiate(&self.m.locals[l].ty).mentions_fvar(id)
                        });
                    if used {
                        return err(pos, format!("cannot clear `{n}`: something depends on it"));
                    }
                    self.m.live.retain(|l| *l != id);
                    self.scope.retain(|(_, v)| *v != x);
                    let new = self.new_goal(gty);
                    self.close(&cur, &new.hole.clone(), pos)?;
                    cur = new;
                }
                Ok(vec![cur])
            }
            TacticKind::Calc(steps) => self.tac_calc(g, steps, pos),
            TacticKind::Omega => self.tac_omega(g, pos).map(|_| vec![]),
            TacticKind::Linarith(extra) => {
                let mk = self.m.mark();
                match self.tac_linarith(g, extra, pos) {
                    Ok(()) => Ok(vec![]),
                    // Over `Int` and `Nat`, linear arithmetic is `omega`'s
                    // (complete there); the extra facts become hypotheses.
                    Err(e)
                        if e.msg.contains("over `Rat`")
                            || e.msg.contains("needs `import Std.Rat`") =>
                    {
                        self.m.rollback(mk);
                        let t = |kind| Tactic { kind, pos };
                        let mut tacs: Vec<Tactic> = extra
                            .iter()
                            .enumerate()
                            .map(|(i, x)| {
                                t(TacticKind::Have(Some(format!("lin✝{i}")), None, x.clone()))
                            })
                            .collect();
                        tacs.push(t(TacticKind::Omega));
                        let mut gs = vec![g.clone()];
                        match self.run_tacs(&tacs, &mut gs) {
                            Ok(()) => Ok(gs),
                            Err(e2) => Err(ElabError {
                                msg: format!(
                                    "{}\n(not over `Rat`, so `linarith` tried `omega`: {})",
                                    e.msg, e2.msg
                                ),
                                ..e
                            }),
                        }
                    }
                    Err(e) => Err(e),
                }
            }
            TacticKind::Ring => self.tac_ring(g, pos).map(|_| vec![]),
            TacticKind::Positivity => self.tac_positivity(g, pos).map(|_| vec![]),
            TacticKind::FieldSimp(extra) => self.tac_field_simp(g, extra, pos).map(|ng| vec![ng]),
            TacticKind::Conv(seq) => {
                let ng = self.tac_conv(g, seq, pos)?;
                // As in Lean, `conv` ends with `try rfl`, at reducible
                // transparency: here, both sides the same term.
                let t = self.m.instantiate(&ng.ty);
                let (h, a) = t.unfold_apps();
                let same =
                    h.const_name().map(|n| &**n) == Some("Eq") && a.len() == 3 && a[1] == a[2];
                let mk = self.m.mark();
                if same && self.tac_rfl(&ng, pos).is_ok() {
                    Ok(vec![])
                } else {
                    self.m.rollback(mk);
                    Ok(vec![ng])
                }
            }
            TacticKind::ConvPath(_) | TacticKind::ConvPattern(_) => err(
                pos,
                "`lhs`, `rhs`, `arg`, `enter` and `pattern` work inside `conv`",
            ),
            // Outside `conv`, `ext x` is `funext x`.
            TacticKind::ConvExt(xs) => {
                let mut seq = Vec::new();
                for x in xs {
                    seq.push(Tactic {
                        kind: TacticKind::Apply(ident("funext", pos)),
                        pos,
                    });
                    seq.push(Tactic {
                        kind: TacticKind::Intro(vec![x.clone()]),
                        pos,
                    });
                }
                let mut goals = vec![g.clone()];
                self.run_tacs(&seq, &mut goals)?;
                Ok(goals)
            }
            TacticKind::Nlinarith(extra) => {
                self.lin_nl = true;
                let r = self.tac_linarith(g, extra, pos);
                self.lin_nl = false;
                r.map(|_| vec![])
            }
            TacticKind::Focus(_)
            | TacticKind::Paren(_)
            | TacticKind::Then(..)
            | TacticKind::First(_)
            | TacticKind::Try(_)
            | TacticKind::AtAll(..)
            | TacticKind::Repeat(_)
            | TacticKind::AllGoals(_)
            | TacticKind::Next(..)
            | TacticKind::Fail(_)
            | TacticKind::Skip => unreachable!(),
        }
    }

    /// Holes not yet filled, as goals.
    fn open_goals(&mut self, gs: Vec<Goal>) -> Vec<Goal> {
        gs.into_iter()
            .filter(|g| crate::meta::is_flex(&self.m.instantiate(&g.hole)))
            .collect()
    }

    /// `refine dite c (fun h => ?_) (fun h => ?_)`; with `split`, then
    /// rewrites each branch with `if_pos h` / `if_neg h` (`dif_…` for a
    /// dependent `if`).
    fn tac_dite(
        &mut self,
        g: &Goal,
        c: ast::Expr,
        h: &str,
        split: Option<bool>,
        pos: Pos,
    ) -> EResult<Vec<Goal>> {
        let mk = |kind: ExprKind| ast::Expr { pos, kind };
        let ident = |n: &str| mk(ExprKind::Ident(n.into(), None));
        let lam = |body: ast::Expr| {
            mk(ExprKind::Lam(
                vec![ast::Binder {
                    name: h.to_string(),
                    ty: None,
                    kind: ast::BinderKind::Explicit,
                    mult: ast::Mult::Many,
                    pos,
                }],
                Box::new(body),
            ))
        };
        let hole = || mk(ExprKind::NamedHole("_".into()));
        let mut dargs = vec![
            Arg::Pos(c.clone()),
            Arg::Pos(lam(hole())),
            Arg::Pos(lam(hole())),
        ];
        if let Some(i) = self.split_inst.clone() {
            dargs.push(Arg::Named("h".into(), ident(&i)));
        }
        let app = mk(ExprKind::App(Box::new(ident("dite")), dargs));
        let refine = Tactic {
            kind: TacticKind::Refine(app),
            pos,
        };
        // `by_cases p` with `p` not decidable: classically, as Lean does
        // (`Or.elim (Classical.em p)`).
        let mut classical = false;
        if split.is_none() && self.st.env.get("Classical.em").is_some() {
            self.enter(g);
            let mk = self.m.mark();
            let prop = Expr::sort(Level::Zero);
            if let Ok(cv) = self.check(&c, &prop) {
                let cv = self.m.instantiate(&cv);
                if self.m.first_unassigned(&cv).is_none() {
                    let d = self.mk_app_const("Decidable", vec![], vec![cv]);
                    let live = self.m.live.clone();
                    classical = !matches!(self.synth(&d, &live, 0, pos), Ok(Some(_)));
                }
            }
            self.m.rollback(mk);
        }
        let mk_m = self.m.mark();
        let r = if classical {
            err(pos, String::new())
        } else {
            self.run_one(&refine, g)
        };
        let goals = match r {
            Ok(gs) => gs,
            Err(e) if split.is_none() && self.st.env.get("Classical.em").is_some() => {
                self.m.rollback(mk_m);
                let em = mk(ExprKind::App(
                    Box::new(ident("Classical.em")),
                    vec![Arg::Pos(c)],
                ));
                let app = mk(ExprKind::App(
                    Box::new(ident("Or.elim")),
                    vec![Arg::Pos(em), Arg::Pos(lam(hole())), Arg::Pos(lam(hole()))],
                ));
                let refine = Tactic {
                    kind: TacticKind::Refine(app),
                    pos,
                };
                self.run_one(&refine, g).map_err(|_| e)?
            }
            Err(e) => return Err(e),
        };
        let Some(dep) = split else {
            return Ok(goals);
        };
        let rules = if dep {
            ["dif_pos", "dif_neg"]
        } else {
            ["if_pos", "if_neg"]
        };
        let mut out = Vec::new();
        for (sub, rule) in goals.iter().zip(rules) {
            self.enter(sub);
            let rw = Tactic {
                kind: TacticKind::Rw(
                    vec![ast::RwRule {
                        rev: false,
                        e: mk(ExprKind::App(
                            Box::new(ident(rule)),
                            vec![Arg::Pos(ident(h))],
                        )),
                    }],
                    None,
                ),
                pos,
            };
            out.extend(self.run_one(&rw, sub)?);
        }
        Ok(out)
    }

    fn intro1(&mut self, g: &Goal, name: Option<&String>, pos: Pos) -> EResult<Goal> {
        self.enter(g);
        let ty = self.goal_ty(g);
        let mut w = ty.clone();
        if !matches!(w.kind(), Kind::Pi(..) | Kind::Let(..)) {
            // Unfolding substitutes the arguments, reducing `(fun x => c) a`
            // as Lean's instantiation does.
            let u = self.whnf(&ty, pos)?;
            w = crate::elab::beta_lams(&self.m.instantiate(&u));
        }
        match w.kind() {
            Kind::Pi(b, d, body) => {
                let (n, visible) = match name {
                    Some(n) if n == "_" => (format!("{}✝", b.name), false),
                    Some(n) if !n.is_empty() => (n.clone(), true),
                    _ => (b.name.to_string(), name.is_some()),
                };
                // `(fun c => p c) x` (from `obtain ⟨x, h⟩`) as `p x`.
                let d = head_beta(&self.m.instantiate(d));
                let x = self
                    .m
                    .push_local_m(&n, d, None, BinderInfo::Default, b.mult);
                if visible {
                    self.scope.push((n, x.clone()));
                }
                let new = self.new_goal(body.instantiate1(&x));
                let lam = self.m.mk_lam(std::slice::from_ref(&x), new.hole.clone());
                self.close(g, &lam, pos)?;
                Ok(new)
            }
            Kind::Let(n, t, v, body) => {
                let nm = match name {
                    Some(s) if !s.is_empty() && s != "_" => s.clone(),
                    _ => n.to_string(),
                };
                let x = self.push_scope_local(&nm, t.clone(), Some(v.clone()), BinderInfo::Default);
                let new = self.new_goal(body.instantiate1(&x));
                let lam = self.m.mk_lam(std::slice::from_ref(&x), new.hole.clone());
                self.close(g, &lam, pos)?;
                Ok(new)
            }
            _ => err(pos, "`intro`: the goal is not a function type or `¬p`"),
        }
    }

    /// `apply f`: unify the conclusion of `f` with the goal; the remaining
    /// arguments are new goals.
    /// The unassigned `_` holes in `e`, each as its applied metavariable.
    fn user_holes(&self, e: &Expr, seen: &mut Vec<u64>, out: &mut Vec<Expr>) {
        if !e.has_mvar() {
            return;
        }
        if let Kind::MVar(id) = e.head().kind() {
            let mv = &self.m.mvars[*id as usize];
            if mv.val.is_none() && mv.origin == MOrigin::Hole && !seen.contains(id) {
                seen.push(*id);
                out.push(e.clone());
            }
            return;
        }
        match e.kind() {
            Kind::App(f, a) => {
                self.user_holes(f, seen, out);
                self.user_holes(a, seen, out)
            }
            Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => {
                self.user_holes(t, seen, out);
                self.user_holes(b, seen, out)
            }
            _ => {}
        }
    }

    fn apply_term(&mut self, g: &Goal, f: Expr, fty: Expr, pos: Pos) -> EResult<Vec<Goal>> {
        let gty = self.goal_ty(g);
        let fty = self.m.instantiate(&fty);
        // Arity of f and of the goal.
        let arity = |s: &mut Self, t: &Expr| -> EResult<usize> {
            let mut t = t.clone();
            let mut n = 0;
            loop {
                let w = s.whnf(&t, pos)?;
                match w.kind() {
                    Kind::Pi(b, d, body) => {
                        let x = s.m.push_local(&b.name, d.clone(), None, b.info);
                        t = body.instantiate1(&x);
                        n += 1;
                        if n > 64 {
                            break;
                        }
                    }
                    _ => break,
                }
            }
            Ok(n)
        };
        let live = self.m.live.clone();
        let nf = arity(self, &fty)?;
        self.m.live = live.clone();
        let ng = arity(self, &gty)?;
        self.m.live = live;
        let first = nf.saturating_sub(ng);
        let mut order: Vec<usize> = vec![first];
        order.extend((0..=nf).filter(|k| *k != first));
        for n in order {
            let mk = self.m.mark();
            let mut t = fty.clone();
            let mut v = f.clone();
            let mut holes = Vec::new();
            let mut ok = true;
            for _ in 0..n {
                let w = self.whnf(&t, pos)?;
                let Kind::Pi(b, d, body) = w.kind() else {
                    ok = false;
                    break;
                };
                let h = self.m.new_mvar(d.clone(), MOrigin::Natural);
                holes.push((h.clone(), d.clone(), b.info));
                v = Expr::app(v, h.clone());
                t = body.instantiate1(&h);
            }
            if ok && self.defeq(&t, &gty, pos)? {
                self.synthesize(false)?;
                // Instances first.
                for (h, d, info) in &holes {
                    if *info == BinderInfo::Instance && crate::meta::is_flex(&self.m.instantiate(h))
                    {
                        let d = self.m.instantiate(d);
                        let live = self.m.live.clone();
                        if let Some(i) = self.synth(&d, &live, 0, pos)? {
                            self.defeq(h, &i, pos)?;
                        }
                    }
                }
                self.close(g, &v, pos)?;
                let mut new = Vec::new();
                let mut dependent = Vec::new();
                for (k, (h, d, _)) in holes.iter().enumerate() {
                    if !crate::meta::is_flex(&self.m.instantiate(h)) {
                        continue;
                    }
                    let ng = Goal {
                        hole: h.clone(),
                        ty: self.clean(d),
                        live: self.m.live.clone(),
                        scope: self.scope.clone(),
                    };
                    let id = match h.head().kind() {
                        Kind::MVar(i) => Some(*i),
                        _ => None,
                    };
                    let dep = holes[k + 1..].iter().any(|(_, d2, _)| {
                        let d2 = self.m.instantiate(d2);
                        id.map(|i| mentions_mvar(&d2, i)).unwrap_or(false)
                    });
                    if dep {
                        dependent.push(ng);
                    } else {
                        new.push(ng);
                    }
                }
                new.extend(dependent);
                return Ok(new);
            }
            self.m.rollback(mk);
        }
        err(
            pos,
            format!(
                "`apply`: cannot unify the conclusion of\n  {}\nwith the goal",
                self.show(&fty)
            ),
        )
    }

    fn tac_rfl(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        let ty = self.goal_ty(g);
        let mut w = ty.clone();
        for _ in 0..2 {
            let (h, args) = w.unfold_apps();
            if let Kind::Const(n, ls) = h.kind() {
                match (&**n, args.len()) {
                    ("Eq", 3) => {
                        if !self.defeq(&args[1], &args[2], pos)? {
                            return err(
                                pos,
                                format!(
                                    "`rfl`: the two sides are not definitionally equal:\n  {}\n  {}",
                                    self.pp(&args[1]),
                                    self.pp(&args[2])
                                ),
                            );
                        }
                        let v = Expr::apps(
                            Expr::cnst("Eq.refl".into(), ls.to_vec()),
                            [args[0].clone(), args[1].clone()],
                        );
                        return self.close(g, &v, pos);
                    }
                    ("Iff", 2) => {
                        if !self.defeq(&args[0], &args[1], pos)? {
                            return err(pos, "`rfl`: the two sides are not the same proposition");
                        }
                        let v = Expr::app(Expr::cnst("Iff.refl".into(), vec![]), args[0].clone());
                        return self.close(g, &v, pos);
                    }
                    _ => {}
                }
            }
            w = self.whnf(&ty, pos)?;
        }
        err(pos, "`rfl`: the goal is not an equality")
    }

    fn tac_assumption(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        let ty = self.goal_ty(g);
        for id in g.live.iter().rev() {
            let hty = self.m.locals[id].ty.clone();
            let mk = self.m.mark();
            if self.defeq(&hty, &ty, pos)? {
                return self.close(g, &Expr::fvar(*id), pos);
            }
            self.m.rollback(mk);
        }
        err(pos, "`assumption`: no hypothesis has the goal's type")
    }

    fn tac_constructor(&mut self, g: &Goal, which: Option<usize>, pos: Pos) -> EResult<Vec<Goal>> {
        let ty = self.goal_ty(g);
        let w = self.whnf(&ty, pos)?;
        let Some(ind) = w.head().const_name().cloned() else {
            return err(pos, "the goal is not an inductive type");
        };
        let Some(DeclKind::Inductive { ctors, .. }) = self.st.env.get(&ind).map(|d| d.kind.clone())
        else {
            return err(pos, format!("`{ind}` is not an inductive type"));
        };
        let cands: Vec<Name> = match which {
            Some(i) => {
                if ctors.len() != 2 {
                    return err(pos, format!("`{ind}` does not have two constructors"));
                }
                vec![ctors[i].clone()]
            }
            None => ctors,
        };
        let mut last = None;
        for c in cands {
            let mk = self.m.mark();
            let (f, fty) = self.const_term(&c, None, pos)?;
            match self.apply_term(g, f, fty, pos) {
                Ok(gs) => return Ok(gs),
                Err(e) => {
                    self.m.rollback(mk);
                    last = Some(e);
                }
            }
        }
        Err(last.unwrap_or(ElabError {
            pos,
            msg: format!("`{ind}` has no constructors"),
            auto: None,
        }))
    }

    /// `run_tac f`: reflect the goal as a `Meta.Goal`, evaluate `f` on it
    /// with every definition unfolding, and run the text it returns.
    fn tac_run(&mut self, g: &Goal, e: &ast::Expr, pos: Pos) -> EResult<Vec<Goal>> {
        if self.st.env.get("Meta.Goal").is_none() {
            return err(pos, "`run_tac` needs `import Std.Meta`");
        }
        let goal_ty = Expr::cnst("Meta.Goal".into(), vec![]);
        let string = Expr::cnst("String".into(), vec![]);
        let fty = Expr::pi(lee_core::expr::Binder::new("g"), goal_ty, string);
        let f = self.check(e, &fty)?;
        self.synthesize(true)?;
        let f = self.m.instantiate(&f);
        if self.m.first_unassigned(&f).is_some() {
            return err(pos, "`run_tac`: the program has unsolved holes");
        }
        let c = |n: &str| Expr::cnst(n.into(), vec![]);
        let mut hyps = Expr::app(
            Expr::cnst("List.nil".into(), vec![Level::Zero]),
            c("Meta.Hyp"),
        );
        for id in g.live.iter().rev() {
            let name = self.m.locals[id].name.to_string();
            let ty = self.m.instantiate(&self.m.locals[id].ty.clone());
            let h = Expr::apps(
                c("Meta.Hyp.mk"),
                [crate::elab::string_lit(&name), self.reflect(&ty)],
            );
            hyps = Expr::apps(
                Expr::cnst("List.cons".into(), vec![Level::Zero]),
                [c("Meta.Hyp"), h, hyps],
            );
        }
        let target = self.goal_ty(g);
        let goal = Expr::apps(c("Meta.Goal.mk"), [hyps, self.reflect(&target)]);
        let prog = Expr::app(f, goal);
        // The VM when the program is closed (fast); otherwise, or if the VM
        // cannot run it, weak head normalization with everything unfolding.
        let mut text = if prog.has_fvar() || prog.has_mvar() {
            None
        } else {
            self.eval_string_vm(&prog)
        };
        if text.is_none() {
            let saved = std::mem::replace(&mut self.m.unfold_all, true);
            text = self.eval_string(&prog);
            self.m.unfold_all = saved;
        }
        let Some(text) = text else {
            return err(pos, "`run_tac`: the program did not evaluate to a string");
        };
        if text.trim().is_empty() {
            return err(pos, "`run_tac`: the program returned no tactics");
        }
        let tacs = match lee_syntax::parser::parse_tactics(&text) {
            Ok(t) => t,
            Err(e) => {
                return err(
                    pos,
                    format!("`run_tac`: in the tactics `{text}`: {}", e.msg),
                )
            }
        };
        let mut goals = vec![g.clone()];
        if let Err(e) = self.run_tacs(&tacs, &mut goals) {
            if let [Tactic {
                kind: TacticKind::Fail(m),
                ..
            }] = &tacs[..]
            {
                return err(pos, m.clone());
            }
            return err(
                pos,
                format!("`run_tac`: in the tactics `{text}`: {}", e.msg),
            );
        }
        Ok(goals)
    }

    /// A term as a `Meta.Expr` value.
    fn reflect(&mut self, e: &Expr) -> Expr {
        let e = self.m.instantiate(e);
        let c = |n: &str| Expr::cnst(n.into(), vec![]);
        let s = |x: &str| crate::elab::string_lit(x);
        let lit = |k: &lee_core::bignum::BigNat| Expr::nat(k.clone());
        if let Some(k) = nat_lit(&e) {
            return Expr::app(
                c("Meta.Expr.lit"),
                Expr::nat(lee_core::bignum::BigNat::from_u64(k)),
            );
        }
        match e.kind() {
            Kind::BVar(i) => Expr::app(
                c("Meta.Expr.bvar"),
                Expr::nat(lee_core::bignum::BigNat::from_u64(*i as u64)),
            ),
            Kind::FVar(id) => {
                let n = self.m.locals[id].name.to_string();
                Expr::app(c("Meta.Expr.fvar"), s(&n))
            }
            Kind::Const(n, _) => Expr::app(c("Meta.Expr.const"), s(n)),
            Kind::App(f, a) => {
                let (f, a) = (f.clone(), a.clone());
                let (rf, ra) = (self.reflect(&f), self.reflect(&a));
                Expr::apps(c("Meta.Expr.app"), [rf, ra])
            }
            Kind::Nat(k) => Expr::app(c("Meta.Expr.lit"), lit(k)),
            Kind::Sort(_) => c("Meta.Expr.sort"),
            Kind::Pi(b, t, body) | Kind::Lam(b, t, body) => {
                let k = if matches!(e.kind(), Kind::Pi(..)) {
                    "Meta.Expr.pi"
                } else {
                    "Meta.Expr.lam"
                };
                let name = b.name.to_string();
                let (t, body) = (t.clone(), body.clone());
                let (rt, rb) = (self.reflect(&t), self.reflect(&body));
                Expr::apps(c(k), [s(&name), rt, rb])
            }
            _ => c("Meta.Expr.other"),
        }
    }

    /// The text of a closed `String` term, run on the VM.
    fn eval_string_vm(&mut self, e: &Expr) -> Option<String> {
        if std::env::var("LEE_META_WHNF").is_ok_and(|v| !v.is_empty()) {
            return None;
        }
        let defs: std::collections::HashMap<_, _> = self
            .st
            .runtime
            .iter()
            .map(|(n, d)| (n.clone(), (d.lparams.clone(), d.value.clone())))
            .collect();
        let src = lee_vm::Source {
            env: &self.st.env,
            defs: &defs,
            externs: &self.st.externs,
            inline: &self.st.macro_inline,
        };
        let mut prog = lee_vm::Program::new(src, Box::new(std::io::sink()));
        prog.eval(e).ok()?.to_string_value()
    }

    /// The text of a closed `String` term, by evaluation.
    fn eval_string(&mut self, e: &Expr) -> Option<String> {
        let w = self.m.whnf(e).ok()?;
        let (h, args) = w.unfold_apps();
        if h.const_name().map(|n| &**n) != Some("String.mk") || args.len() != 1 {
            return None;
        }
        let mut l = args[0].clone();
        let mut out = String::new();
        loop {
            let w = self.m.whnf(&l).ok()?;
            let (h, args) = w.unfold_apps();
            match (h.const_name().map(|n| n.to_string()).as_deref(), args.len()) {
                (Some("List.nil"), 1) => return Some(out),
                (Some("List.cons"), 3) => {
                    let ch = self.m.whnf(&args[1]).ok()?;
                    let (ch_h, ch_args) = ch.unfold_apps();
                    if ch_h.const_name().map(|n| &**n) != Some("Char.mk") || ch_args.is_empty() {
                        return None;
                    }
                    let n = self.m.whnf(&ch_args[0]).ok()?;
                    let Kind::Nat(n) = n.kind() else { return None };
                    out.push(char::from_u32(n.to_u64()? as u32)?);
                    l = args[2].clone();
                }
                _ => return None,
            }
        }
    }

    /// `sat_decide`: the goal `∀ a, Sat.evalF a F = false` with `F` closed.
    /// `F` is evaluated, the solver in `crate::sat` finds a certificate, and
    /// `Sat.unsat` with `decide` on `Sat.check` closes the goal.
    fn tac_sat_decide(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        if self.st.env.get("Sat.unsat").is_none() {
            return err(pos, "`sat_decide` needs `import Std.Sat`");
        }
        let ty = self.goal_ty(g);
        let ty = self.whnf(&ty, pos)?;
        let shape = || {
            err(
                pos,
                "`sat_decide`: the goal is not `∀ a, Sat.evalF a F = false`",
            )
        };
        let Kind::Pi(_, _, body) = ty.kind() else {
            return shape();
        };
        let (h, args) = body.unfold_apps();
        if h.const_name().map(|n| &**n) != Some("Eq") || args.len() != 3 {
            return shape();
        }
        let (eh, eargs) = args[1].unfold_apps();
        if eh.const_name().map(|n| &**n) != Some("Sat.evalF") || eargs.len() != 2 {
            return shape();
        }
        let f = eargs[1].clone();
        if f.bvar_range() > 0 || f.has_fvar() || f.has_mvar() {
            return err(pos, "`sat_decide`: the formula must be closed");
        }
        let v = self.sat_refute(&f, None, None, "sat_decide", pos)?;
        self.close(g, &v, pos)
    }

    /// `bool_decide`: `∀ a, Sat.evalB a e = true`, or `∀ a, Sat.evalB a x =
    /// Sat.evalB a y` (through `Sat.equiv_of`), with closed expressions: the
    /// Tseitin CNF of `e` (`Sat.tseitin`) is refuted by a certificate and
    /// `Sat.tautology` gives the goal.
    fn tac_bool_decide(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        if self.st.env.get("Sat.tautology").is_none() {
            return err(pos, "`bool_decide` needs `import Std.BitBlast`");
        }
        let ty = self.goal_ty(g);
        let ty = self.whnf(&ty, pos)?;
        let shape = || {
            err(
                pos,
                "`bool_decide`: the goal is not `∀ a, Sat.evalB a e = true` or `∀ a, Sat.evalB a x = Sat.evalB a y`",
            )
        };
        let Kind::Pi(_, _, body) = ty.kind() else {
            return shape();
        };
        let (h, args) = body.unfold_apps();
        if h.const_name().map(|n| &**n) != Some("Eq") || args.len() != 3 {
            return shape();
        }
        let side = |e: &Expr| -> Option<Expr> {
            let (eh, eargs) = e.unfold_apps();
            (eh.const_name().map(|n| &**n) == Some("Sat.evalB") && eargs.len() == 2)
                .then(|| eargs[1].clone())
        };
        let c = |n: &str| Expr::cnst(n.into(), vec![]);
        let Some(x) = side(&args[1]) else {
            return shape();
        };
        let rhs_true = args[2].bvar_range() == 0
            && self.whnf(&args[2], pos)?.const_name().map(|n| &**n) == Some("Bool.true");
        let (e, pair) = if rhs_true {
            (x, None)
        } else if let Some(y) = side(&args[2]) {
            let e = Expr::app(
                c("Sat.BExp.not"),
                Expr::apps(c("Sat.BExp.xor"), [x.clone(), y.clone()]),
            );
            (e, Some((x, y)))
        } else {
            return shape();
        };
        if e.bvar_range() > 0 || e.has_fvar() || e.has_mvar() {
            return err(pos, "`bool_decide`: the expression must be closed");
        }
        let Some(be) = self.read_logged(|s| s.read_bexp(&e)) else {
            return err(pos, "`bool_decide`: could not evaluate the expression");
        };
        let clauses = tseitin(&be);

        let base = Expr::app(c("Sat.varBound"), e.clone());
        let f = self.mk_app_const("Sat.tseitin", vec![], vec![base.clone(), e.clone()]);
        let h = self.sat_refute(
            &f,
            Some(clauses),
            Some(be.var_bound() as usize),
            "bool_decide",
            pos,
        )?;
        // `belowB base e = true`, evaluated by the kernel
        let below = self.mk_app_const("Sat.belowB", vec![], vec![base.clone(), e.clone()]);
        let below_ty = self.mk_app_const(
            "Eq",
            vec![Level::succ(Level::Zero)],
            vec![c("Bool"), below.clone(), c("Bool.true")],
        );
        let inst = self.mk_app_const("Bool.decEq", vec![], vec![below, c("Bool.true")]);
        let refl = self.mk_app_const(
            "Eq.refl",
            vec![Level::succ(Level::Zero)],
            vec![c("Bool"), c("Bool.true")],
        );
        let hb = self.mk_app_const("of_decide_eq_true", vec![], vec![below_ty, inst, refl]);
        let mut v = self.mk_app_const("Sat.tautology", vec![], vec![base, e, hb, h]);
        if let Some((x, y)) = pair {
            v = self.mk_app_const("Sat.equiv_of", vec![], vec![x, y, v]);
        }
        self.close(g, &v, pos)
    }

    /// `bv_decide`: `∀ …, l = r` with `l r : Bool`, `Bits n` or `List
    /// Bool`. A `Bits n` variable becomes `Bits.ofFun n f`
    /// (`Bits.forall_intro`); both sides are reduced to bits, each bit is
    /// read as a `Sat.BExp` over the atoms it is built from (`&&`, `||`,
    /// `!`, `!=` on `Bool`; anything else is an atom), and the bits whose
    /// expressions differ are proved equal by `Sat.equiv_of`.
    fn tac_bv_decide(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        if self.st.env.get("Bits.forall_intro").is_none() {
            return err(pos, "`bv_decide` needs `import Std.BvDecide`");
        }
        let c = |n: &str| Expr::cnst(n.into(), vec![]);
        let one = vec![Level::succ(Level::Zero)];
        // Introduce the variables.
        let mut g = g.clone();
        loop {
            self.enter(&g);
            let ty = self.goal_ty(&g);
            let w = self.whnf(&ty, pos)?;
            let Kind::Pi(b, d, _) = w.kind() else {
                break;
            };
            let dw = self.whnf(d, pos)?;
            let (dh, dargs) = dw.unfold_apps();
            let name = b.name.to_string();
            let x_goal = self.intro1(&g, Some(&name), pos)?;
            if dh.const_name().map(|n| &**n) == Some("Bits") && dargs.len() == 1 {
                self.enter(&x_goal);
                let n = dargs[0].clone();
                let x = self.scope.last().map(|(_, e)| e.clone()).unwrap();
                let body = self.goal_ty(&x_goal);
                let p = self.m.mk_lam(std::slice::from_ref(&x), body);
                let fty = Expr::pi(lee_core::expr::Binder::new("i"), c("Nat"), c("Bool"));
                let live = self.m.live.clone();
                let f = self
                    .m
                    .push_local(&format!("{name}_bits"), fty, None, BinderInfo::Default);
                let of = self.mk_app_const("Bits.ofFun", vec![], vec![n.clone(), f.clone()]);
                let hty = self
                    .m
                    .mk_pi(std::slice::from_ref(&f), Expr::app(p.clone(), of));
                self.m.live = live;
                let h = self.new_goal(hty);
                let v =
                    self.mk_app_const("Bits.forall_intro", vec![], vec![n, p, h.hole.clone(), x]);
                self.close(&x_goal, &v, pos)?;
                g = self.intro1(&h, Some(&format!("{name}_bits")), pos)?;
            } else {
                g = x_goal;
            }
        }
        self.enter(&g);
        let ty = self.goal_ty(&g);
        let ty = self.whnf(&ty, pos)?;
        let (h, args) = ty.unfold_apps();
        if h.const_name().map(|n| &**n) != Some("Eq") || args.len() != 3 {
            return err(pos, "`bv_decide`: the goal is not an equation");
        }
        let t = self.whnf(&args[0], pos)?;
        let (th, targs) = t.unfold_apps();
        let mode = match (
            th.const_name().map(|n| n.to_string()).as_deref(),
            targs.len(),
        ) {
            (Some("Bool"), 0) => 0,
            (Some("Bits"), 1) => 1,
            (Some("List"), 1) => {
                let el = self.whnf(&targs[0], pos)?;
                if el.const_name().map(|n| &**n) != Some("Bool") {
                    return err(pos, "`bv_decide`: a list must be of `Bool`");
                }
                2
            }
            _ => {
                return err(
                    pos,
                    "`bv_decide`: the sides must be `Bool`, `Bits n` or `List Bool`",
                )
            }
        };
        let (l, r) = (args[1].clone(), args[2].clone());
        // Bits, with the length index (`Bits`) or the element type (`List`)
        let spine = |s: &mut Self, e: &Expr| -> Option<BvSpine> {
            let mut out = Vec::new();
            let mut e = e.clone();
            loop {
                let w = s.m.whnf(&e).ok()?;
                let (h, a) = w.unfold_apps();
                let n = h.const_name()?.to_string();
                match (mode, n.as_str(), a.len()) {
                    (1, "Bits.cons", 3) | (2, "List.cons", 3) => {
                        out.push((a[0].clone(), a[1].clone(), a[2].clone()));
                        e = a[2].clone();
                    }
                    (1, "Bits.nil", 0) | (2, "List.nil", 1) => return Some((out, w)),
                    _ => return None,
                }
            }
        };
        let pairs: Vec<(Expr, Expr, Expr, Expr, Expr)>;
        let nil: Option<Expr>;
        if mode == 0 {
            pairs = vec![(
                Expr::sort(Level::Zero),
                l.clone(),
                r.clone(),
                l.clone(),
                r.clone(),
            )];
            nil = None;
        } else {
            let sl = self.read_logged(|s| spine(s, &l));
            let sr = self.read_logged(|s| spine(s, &r));
            let (Some((sl, nl)), Some((sr, _))) = (sl, sr) else {
                return err(pos, "`bv_decide`: a side does not reduce to a list of bits");
            };
            if sl.len() != sr.len() {
                return err(pos, "`bv_decide`: the sides have different lengths");
            }
            pairs = sl
                .into_iter()
                .zip(sr)
                .map(|((n, a, xs), (_, b, ys))| (n, a, b, xs, ys))
                .collect();
            nil = Some(nl);
        }
        // Read every bit into one hash-consed DAG, the left sides first.
        let t0 = std::time::Instant::now();
        let mut rd = BvRead::default();
        let mut roots = Vec::new();
        for (_, a, b, _, _) in &pairs {
            let x = self.read_logged(|s| s.bv_read(a, &mut rd));
            let y = self.read_logged(|s| s.bv_read(b, &mut rd));
            match (x, y) {
                (Some(x), Some(y)) => roots.push((x, y)),
                _ => return err(pos, "`bv_decide`: could not evaluate a bit"),
            }
        }
        let sig = rd.simulate();
        let t1 = std::time::Instant::now();
        // Sweep: a node computing the same function as an earlier one (by
        // simulation) is proved equal to it, the classes below being
        // variables; the proof becomes a hypothesis and the node joins the
        // earlier node's class.
        let mut first: HashMap<Vec<u64>, u32> = HashMap::new();
        let mut cuts = 0usize;
        for n in 0..rd.nodes.len() as u32 {
            if matches!(rd.nodes[n as usize], BvNode::Atom(_) | BvNode::Const(_)) {
                continue;
            }
            let r = match first.get(&sig[n as usize]) {
                Some(r) => *r,
                None => {
                    first.insert(sig[n as usize].clone(), n);
                    continue;
                }
            };
            let Some(p) = self.bv_try(n, r, &rd, pos)? else {
                continue;
            };
            let (tn, tr) = (rd.term[n as usize].clone(), rd.term[r as usize].clone());
            let ety = self.mk_app_const("Eq", one.clone(), vec![c("Bool"), tn, tr]);
            let (ng, hc) = self.bv_have(&g, &format!("bv_cut{cuts}"), ety, p, pos)?;
            g = ng;
            cuts += 1;
            let j = match rd.class.get(&r) {
                Some((j, _)) => *j,
                None => {
                    let j = rd.atoms.len();
                    let t = rd.term[r as usize].clone();
                    rd.atoms.push((t.clone(), t, None));
                    rd.rep.insert(j, r);
                    rd.class.insert(r, (j, None));
                    j
                }
            };
            rd.class.insert(n, (j, Some(hc)));
        }
        if std::env::var("LEE_SATDEBUG").is_ok() {
            eprintln!(
                "bv_decide: {} nodes, {cuts} cut points; read {:?}, sweep {:?}",
                rd.nodes.len(),
                t1 - t0,
                t1.elapsed()
            );
        }
        let t2 = std::time::Instant::now();
        // One proof per bit.
        let mut proofs = Vec::new();
        for (k, (x, y)) in roots.into_iter().enumerate() {
            let a = pairs[k].1.clone();
            if x == y {
                proofs.push(self.mk_app_const("Eq.refl", one.clone(), vec![c("Bool"), a]));
                continue;
            }
            if let (Some((i, _)), Some((j, _))) = (rd.class.get(&x), rd.class.get(&y)) {
                if i == j {
                    let p = self.bv_link(x, y, &rd);
                    proofs.push(p);
                    continue;
                }
            }
            match self.bv_try(x, y, &rd, pos)? {
                Some(p) => proofs.push(p),
                None => {
                    // A counterexample over the inputs alone.
                    let full = BExp::Not(Box::new(BExp::Xor(
                        Box::new(rd.cone_full(x)),
                        Box::new(rd.cone_full(y)),
                    )));
                    let cl = tseitin(&full);
                    let nv = cl
                        .iter()
                        .flatten()
                        .map(|l| l.unsigned_abs())
                        .max()
                        .unwrap_or(0);
                    let which = if mode == 0 {
                        String::new()
                    } else {
                        format!("bit {k}: ")
                    };
                    match crate::sat::solve(nv as usize, &cl, 200_000) {
                        crate::sat::Outcome::Sat(m) => {
                            let shown: Vec<String> = rd
                                .atoms
                                .iter()
                                .enumerate()
                                .filter(|(i, _)| !rd.rep.contains_key(i))
                                .map(|(i, a)| {
                                    format!(
                                        "{} ↦ {}",
                                        self.show(&a.0),
                                        m.get(i).copied().unwrap_or(false)
                                    )
                                })
                                .collect();
                            return err(
                                pos,
                                format!(
                                    "`bv_decide`: {which}the sides differ when {}",
                                    shown.join(", ")
                                ),
                            );
                        }
                        _ => return err(pos, format!("`bv_decide`: {which}the solver gave up")),
                    }
                }
            }
        }
        let v = if mode == 0 {
            proofs.pop().unwrap()
        } else {
            let nil = nil.unwrap();
            let tt = self.infer(&nil, pos)?;
            let mut v = self.mk_app_const("Eq.refl", one.clone(), vec![tt, nil]);
            for ((n, a, b, xs, ys), p) in pairs.into_iter().zip(proofs).rev() {
                v = if mode == 1 {
                    self.mk_app_const("Bits.cons_congr", vec![], vec![n, a, b, xs, ys, p, v])
                } else {
                    self.mk_app_const("List.cons_congr", vec![], vec![a, b, xs, ys, p, v])
                };
            }
            v
        };
        let t3 = std::time::Instant::now();
        let r = self.close(&g, &v, pos);
        if std::env::var("LEE_SATDEBUG").is_ok() {
            eprintln!("bv_decide: bits {:?}, close {:?}", t3 - t2, t3.elapsed());
        }
        r
    }

    /// `term(x) = term(y)` for two members of one class.
    fn bv_link(&mut self, x: u32, y: u32, rd: &BvRead) -> Expr {
        let one = vec![Level::succ(Level::Zero)];
        let bool_ty = Expr::cnst("Bool".into(), vec![]);
        let tx = rd.term[x as usize].clone();
        let ty = rd.term[y as usize].clone();
        if x == y {
            return self.mk_app_const("Eq.refl", one, vec![bool_ty, tx]);
        }
        let (j, hx) = rd.class[&x].clone();
        let (_, hy) = rd.class[&y].clone();
        let rt = rd.term[rd.rep[&j] as usize].clone();
        match (hx, hy) {
            (Some(hx), None) => hx,
            (None, Some(hy)) => self.mk_app_const("Eq.symm", one, vec![bool_ty, ty, tx, hy]),
            (Some(hx), Some(hy)) => {
                let sy = self.mk_app_const(
                    "Eq.symm",
                    one.clone(),
                    vec![bool_ty.clone(), ty.clone(), rt.clone(), hy],
                );
                self.mk_app_const("Eq.trans", one, vec![bool_ty, tx, rt, ty, hx, sy])
            }
            (None, None) => self.mk_app_const("Eq.refl", one, vec![bool_ty, tx]),
        }
    }

    /// A proof of `term(u) = term(v)` when the solver refutes their
    /// difference, classes below them being variables.
    fn bv_try(&mut self, u: u32, v: u32, rd: &BvRead, pos: Pos) -> EResult<Option<Expr>> {
        let c = |n: &str| Expr::cnst(n.into(), vec![]);
        let one = vec![Level::succ(Level::Zero)];
        // Classes are variables; a counterexample in which a class variable
        // differs from what its member computes from the inputs is
        // spurious, and that class is expanded instead.
        let mut expand: std::collections::HashSet<usize> = Default::default();
        let (cu, cv, ue, ve, used) = loop {
            let (mut cu, mut cv) = (HashMap::new(), HashMap::new());
            let ue = rd.cone(u, true, &mut cu, &expand);
            let ve = rd.cone(v, true, &mut cv, &expand);
            // the variables used, numbered from 0 for this proof
            let mut used: Vec<usize> = Vec::new();
            ue.vars(&mut used);
            ve.vars(&mut used);
            used.sort_unstable();
            used.dedup();
            let ren: HashMap<usize, u64> = used
                .iter()
                .enumerate()
                .map(|(k, v)| (*v, k as u64))
                .collect();
            let (ue, ve) = (ue.rename(&ren), ve.rename(&ren));
            let e = BExp::Not(Box::new(BExp::Xor(
                Box::new(ue.clone()),
                Box::new(ve.clone()),
            )));
            let clauses = tseitin(&e);
            let nv = clauses
                .iter()
                .flatten()
                .map(|l| l.unsigned_abs())
                .max()
                .unwrap_or(0);
            match crate::sat::solve(nv as usize, &clauses, 200_000) {
                crate::sat::Outcome::Unsat(_) => break (cu, cv, ue, ve, used),
                crate::sat::Outcome::Unknown => return Ok(None),
                crate::sat::Outcome::Sat(m0) => {
                    let mut m = vec![false; rd.atoms.len()];
                    for (k, v) in used.iter().enumerate() {
                        m[*v] = m0.get(k).copied().unwrap_or(false);
                    }
                    let val = rd.eval(&m);
                    let mut grew = false;
                    for (j, x) in cu.iter().chain(cv.iter()) {
                        if m.get(*j).copied().unwrap_or(false) != val[*x as usize]
                            && expand.insert(*j)
                        {
                            grew = true;
                        }
                    }
                    if !grew {
                        return Ok(None);
                    }
                }
            }
        };
        let e = BExp::Not(Box::new(BExp::Xor(
            Box::new(ue.clone()),
            Box::new(ve.clone()),
        )));
        let clauses = tseitin(&e);
        let (ex, ux, vx) = (bexp_term(&e), bexp_term(&ue), bexp_term(&ve));
        let base = Expr::app(c("Sat.varBound"), ex.clone());
        let f = self.mk_app_const("Sat.tseitin", vec![], vec![base.clone(), ex.clone()]);
        let h = self.sat_refute(&f, Some(clauses), Some(used.len()), "bv_decide", pos)?;
        let below = self.mk_app_const("Sat.belowB", vec![], vec![base.clone(), ex.clone()]);
        let below_ty = self.mk_app_const(
            "Eq",
            one.clone(),
            vec![c("Bool"), below.clone(), c("Bool.true")],
        );
        let inst = self.mk_app_const("Bool.decEq", vec![], vec![below, c("Bool.true")]);
        let refl = self.mk_app_const("Eq.refl", one.clone(), vec![c("Bool"), c("Bool.true")]);
        let hb = self.mk_app_const("of_decide_eq_true", vec![], vec![below_ty, inst, refl]);
        let taut = self.mk_app_const("Sat.tautology", vec![], vec![base, ex, hb, h]);
        let eqv = self.mk_app_const("Sat.equiv_of", vec![], vec![ux.clone(), vx.clone(), taut]);
        // The two environments: a class is the member each side cut at.
        let bool_ty = c("Bool");
        let nil = Expr::app(
            Expr::cnst("List.nil".into(), vec![Level::Zero]),
            bool_ty.clone(),
        );
        let cons = |x: &Expr, xs: Expr| {
            Expr::apps(
                Expr::cnst("List.cons".into(), vec![Level::Zero]),
                [bool_ty.clone(), x.clone(), xs],
            )
        };
        let (mut l, mut r) = (nil.clone(), nil.clone());
        let list_bool = Expr::app(
            Expr::cnst("List".into(), vec![Level::Zero]),
            bool_ty.clone(),
        );
        let mut hl = self.mk_app_const("Eq.refl", one.clone(), vec![list_bool, nil]);
        for &i in used.iter().rev() {
            let (tl, tr, h1) = match rd.rep.get(&i) {
                None => {
                    let t = rd.atoms[i].0.clone();
                    let h =
                        self.mk_app_const("Eq.refl", one.clone(), vec![bool_ty.clone(), t.clone()]);
                    (t.clone(), t, h)
                }
                Some(rep) => {
                    let mu = cu.get(&i).or(cv.get(&i)).copied().unwrap_or(*rep);
                    let mv = cv.get(&i).copied().unwrap_or(mu);
                    let h = self.bv_link(mu, mv, rd);
                    (
                        rd.term[mu as usize].clone(),
                        rd.term[mv as usize].clone(),
                        h,
                    )
                }
            };
            hl = self.mk_app_const(
                "List.cons_congr",
                vec![],
                vec![tl.clone(), tr.clone(), l.clone(), r.clone(), h1, hl],
            );
            l = cons(&tl, l);
            r = cons(&tr, r);
        }
        let p = self.mk_app_const("Sat.equiv_env", vec![], vec![ux, vx, eqv, l, r, hl]);
        Ok(Some(p))
    }

    /// Adds the hypothesis `name : ty := p` to the goal.
    fn bv_have(
        &mut self,
        g: &Goal,
        name: &str,
        ty: Expr,
        p: Expr,
        pos: Pos,
    ) -> EResult<(Goal, Expr)> {
        self.enter(g);
        let gty = self.goal_ty(g);
        // `let`, not `(fun h => …) p`: instantiating would substitute the
        // proof into the rest at every hypothesis.
        let x = self.push_scope_local(name, ty, Some(p), BinderInfo::Default);
        let ng = self.new_goal(gty);
        let v = self.m.mk_lam(std::slice::from_ref(&x), ng.hole.clone());
        self.close(g, &v, pos)?;
        let h = self.scope.last().map(|(_, e)| e.clone()).unwrap();
        Ok((ng, h))
    }

    /// A `Bool` term as a node of `rd`'s DAG: `and`, `or`, `not`, `bne` on
    /// `Bool` and the constants are read through, unfolding one definition
    /// at a time until one of them shows; anything that does not unfold is
    /// an atom (an input).
    fn bv_read(&mut self, t: &Expr, rd: &mut BvRead) -> Option<u32> {
        if let Some(b) = rd.memo.get(t) {
            return Some(*b);
        }
        let mut cur = t.clone();
        let node = loop {
            cur = self.m.whnf_core(&cur).ok()?;
            let (h, args) = cur.unfold_apps();
            if let Some(n) = h.const_name() {
                match (&**n, args.len()) {
                    ("Bool.true", 0) => break BvNode::Const(true),
                    ("Bool.false", 0) => break BvNode::Const(false),
                    ("and", 2) | ("or", 2) => {
                        let x = self.bv_read(&args[0], rd)?;
                        let y = self.bv_read(&args[1], rd)?;
                        break if &**n == "and" {
                            BvNode::And(x, y)
                        } else {
                            BvNode::Or(x, y)
                        };
                    }
                    ("not", 1) => break BvNode::Not(self.bv_read(&args[0], rd)?),
                    ("bne", 4)
                        if self.m.whnf(&args[0]).ok()?.const_name().map(|n| &**n)
                            == Some("Bool") =>
                    {
                        let x = self.bv_read(&args[2], rd)?;
                        let y = self.bv_read(&args[3], rd)?;
                        break BvNode::Xor(x, y);
                    }
                    _ => {}
                }
            }
            match self.m.unfold_head(&cur) {
                Some(u) => cur = u,
                None => {
                    // An atom, its closed arguments evaluated so that
                    // `f (0 + 1)` and `f 1` are the same input.
                    let mut key = h.clone();
                    for a in &args {
                        let a = if a.has_fvar() || a.has_mvar() || a.bvar_range() > 0 {
                            a.clone()
                        } else {
                            self.m.whnf(a).ok()?
                        };
                        key = Expr::app(key, a);
                    }
                    let i = match rd.index.get(&key) {
                        Some(i) => *i,
                        None => {
                            rd.atoms.push((key.clone(), key.clone(), None));
                            rd.index.insert(key, rd.atoms.len() - 1);
                            rd.atoms.len() - 1
                        }
                    };
                    break BvNode::Atom(i);
                }
            }
        };
        let id = match rd.hashcons.get(&node) {
            Some(id) => *id,
            None => {
                rd.nodes.push(node.clone());
                rd.term.push(t.clone());
                rd.hashcons.insert(node, rd.nodes.len() as u32 - 1);
                rd.nodes.len() as u32 - 1
            }
        };
        rd.memo.insert(t.clone(), id);
        Some(id)
    }

    /// `smt`: the goal and the hypotheses that translate (propositional
    /// connectives, `=`, `≤`, `<` over `Nat` with `+`, `*`, truncated `-`,
    /// `/` and `%` by literals, and `Bool`) go to z3 (`LEE_Z3`, else `z3`
    /// on the path) as SMT-LIB; when z3 finds the negated goal
    /// unsatisfiable, the goal over its local context becomes a new axiom
    /// `<declaration>.smt_<k>`, declared before the declaration, so that
    /// every claim of the solver shows among the axioms a theorem uses.
    fn tac_smt(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        self.enter(g);
        let goal = self.goal_ty(g);
        let mut lps = Vec::new();
        goal.level_params(&mut lps);
        if !lps.is_empty() || goal.has_mvar() {
            return err(pos, "`smt`: the goal has universe parameters or holes");
        }
        let mut sx = SmtCtx::default();
        let Some(gs) = self.smt_prop(&goal, &mut sx) else {
            return err(pos, "`smt`: the goal is not a formula `smt` understands");
        };
        let mut used: Vec<u64> = Vec::new();
        let mut asserts = Vec::new();
        for id in self.m.live.clone() {
            let d = self.m.locals[&id].clone();
            let ty = self.m.instantiate(&d.ty);
            if !self.is_prop(&ty) {
                continue;
            }
            let save = sx.clone();
            match self.smt_prop(&ty, &mut sx) {
                Some(t) => {
                    asserts.push(t);
                    used.push(id);
                }
                None => sx = save,
            }
        }
        let mut q = String::from("(set-logic ALL)\n");
        for (n, b) in &sx.decls {
            q += &format!("(declare-const {n} {})\n", if *b { "Bool" } else { "Int" });
            if !*b {
                q += &format!("(assert (>= {n} 0))\n");
            }
        }
        for a in &asserts {
            q += &format!("(assert {a})\n");
        }
        q += &format!("(assert (not {gs}))\n(check-sat)\n");
        let z3 = std::env::var("LEE_Z3").unwrap_or_else(|_| "z3".into());
        let out = std::process::Command::new(&z3)
            .args(["-in", "-T:30"])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .and_then(|mut c| {
                use std::io::Write;
                c.stdin.take().unwrap().write_all(q.as_bytes())?;
                c.wait_with_output()
            });
        let out = match out {
            Ok(o) => String::from_utf8_lossy(&o.stdout).trim().to_string(),
            Err(e) => return err(pos, format!("`smt`: cannot run `{z3}`: {e}")),
        };
        if out != "unsat" {
            return err(pos, format!("`smt`: z3 says `{out}`, not `unsat`"));
        }
        // The axiom: the goal over the locals it and the used hypotheses
        // mention, with what their types mention.
        let mut keep: std::collections::HashSet<u64> = used.iter().copied().collect();
        collect_fvars(&goal, &mut keep);
        loop {
            let before = keep.len();
            for id in keep.clone() {
                let ty = self.m.instantiate(&self.m.locals[&id].ty);
                collect_fvars(&ty, &mut keep);
            }
            if keep.len() == before {
                break;
            }
        }
        let xs: Vec<Expr> = self
            .m
            .live
            .iter()
            .filter(|i| keep.contains(i))
            .map(|i| Expr::fvar(*i))
            .collect();
        let ty = self.m.mk_pi(&xs, goal.clone());
        let mut lps = Vec::new();
        ty.level_params(&mut lps);
        if ty.has_fvar() || !lps.is_empty() {
            return err(
                pos,
                "`smt`: the goal depends on a local definition or a universe parameter",
            );
        }
        let decl = self.st.cur_decl.borrow().clone();
        let k = self.st.tac_axioms.borrow().len();
        let name = format!("{decl}.smt_{k}");
        self.st
            .tac_axioms
            .borrow_mut()
            .push(lee_core::syntax::Command::Axiom {
                name: name.as_str().into(),
                lparams: vec![],
                ty,
            });
        let v = Expr::apps(Expr::cnst(name.as_str().into(), vec![]), xs);
        // The axiom is declared only after elaboration (before the kernel
        // checks the declaration), so the hole is filled without the
        // elaborator looking at its type.
        let (h, args) = g.hole.unfold_apps();
        let Kind::MVar(id) = h.kind() else {
            return err(pos, "internal: `smt`'s goal is not a hole");
        };
        let ids: Vec<u64> = args
            .iter()
            .filter_map(|a| match a.kind() {
                Kind::FVar(i) => Some(*i),
                _ => None,
            })
            .collect();
        if ids.len() != args.len() {
            return err(pos, "internal: `smt`'s hole is not applied to locals");
        }
        let mut lam = v.abstract_fvars(&ids);
        for (i, fid) in ids.iter().enumerate().rev() {
            let d = &self.m.locals[fid];
            let ty = self.m.instantiate(&d.ty).abstract_fvars(&ids[..i]);
            let b = lee_core::expr::Binder {
                name: d.name.clone(),
                mult: lee_core::expr::Mult::Many,
                info: BinderInfo::Default,
            };
            lam = Expr::lam(b, ty, lam);
        }
        self.m.assign(*id, lam);
        Ok(())
    }

    fn is_prop(&mut self, ty: &Expr) -> bool {
        match self.m.infer(ty).and_then(|s| self.m.whnf(&s)) {
            Ok(s) => matches!(s.kind(), Kind::Sort(l) if l.is_zero()),
            Err(_) => false,
        }
    }

    /// A proposition in SMT-LIB.
    fn smt_prop(&mut self, p: &Expr, sx: &mut SmtCtx) -> Option<String> {
        if let Kind::Pi(_, d, b) = p.kind() {
            if b.bvar_range() == 0 && self.is_prop(d) {
                let a = self.smt_prop(d, sx)?;
                let c = self.smt_prop(b, sx)?;
                return Some(format!("(=> {a} {c})"));
            }
            return None;
        }
        let (h, args) = p.unfold_apps();
        let n = h.const_name()?.to_string();
        let r = match (n.as_str(), args.len()) {
            ("True", 0) => "true".into(),
            ("False", 0) => "false".into(),
            ("And", 2) | ("Or", 2) | ("Iff", 2) => {
                let a = self.smt_prop(&args[0], sx)?;
                let b = self.smt_prop(&args[1], sx)?;
                let op = match n.as_str() {
                    "And" => "and",
                    "Or" => "or",
                    _ => "=",
                };
                format!("({op} {a} {b})")
            }
            ("Not", 1) => format!("(not {})", self.smt_prop(&args[0], sx)?),
            ("Eq", 3) | ("Ne", 3) => {
                let t = self.m.whnf(&args[0]).ok()?;
                let e = match t.const_name().map(|n| n.to_string()).as_deref() {
                    Some("Nat") => {
                        format!(
                            "(= {} {})",
                            self.smt_nat(&args[1], sx)?,
                            self.smt_nat(&args[2], sx)?
                        )
                    }
                    Some("Bool") => format!(
                        "(= {} {})",
                        self.smt_bool(&args[1], sx)?,
                        self.smt_bool(&args[2], sx)?
                    ),
                    _ => return None,
                };
                if n == "Ne" {
                    format!("(not {e})")
                } else {
                    e
                }
            }
            ("LE.le", 4) | ("LT.lt", 4) | ("GE.ge", 4) | ("GT.gt", 4) => {
                let t = self.m.whnf(&args[0]).ok()?;
                if t.const_name().map(|n| &**n) != Some("Nat") {
                    return None;
                }
                let a = self.smt_nat(&args[2], sx)?;
                let b = self.smt_nat(&args[3], sx)?;
                let op = match n.as_str() {
                    "LE.le" => "<=",
                    "LT.lt" => "<",
                    "GE.ge" => ">=",
                    _ => ">",
                };
                format!("({op} {a} {b})")
            }
            _ => {
                // an abbreviation (`¬`, `≠`, …): unfold once
                let u = self.m.unfold_head(p)?;
                let u = self.m.whnf_core(&u).ok()?;
                return self.smt_prop(&u, sx);
            }
        };
        Some(r)
    }

    /// A `Nat` term in SMT-LIB (an `Int` at least 0).
    fn smt_nat(&mut self, e: &Expr, sx: &mut SmtCtx) -> Option<String> {
        if let Kind::Nat(n) = e.kind() {
            return Some(n.to_string());
        }
        let (h, args) = e.unfold_apps();
        let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
        let bin = |n: &str| -> Option<&'static str> {
            Some(match n {
                "HAdd.hAdd" | "Add.add" | "Nat.add" => "+",
                "HMul.hMul" | "Mul.mul" | "Nat.mul" => "*",
                "HSub.hSub" | "Sub.sub" | "Nat.sub" => "-",
                "HDiv.hDiv" | "Div.div" | "Nat.div" => "div",
                "HMod.hMod" | "Mod.mod" | "Nat.mod" => "mod",
                _ => return None,
            })
        };
        let arity = match name.as_str() {
            "HAdd.hAdd" | "HMul.hMul" | "HSub.hSub" | "HDiv.hDiv" | "HMod.hMod" => 6,
            "Add.add" | "Mul.mul" | "Sub.sub" | "Div.div" | "Mod.mod" => 4,
            _ => 2,
        };
        if let Some(op) = bin(&name) {
            if args.len() == arity {
                let a = self.smt_nat(&args[arity - 2], sx)?;
                let b = self.smt_nat(&args[arity - 1], sx)?;
                let s = match op {
                    "-" => format!("(ite (>= {a} {b}) (- {a} {b}) 0)"),
                    "div" | "mod" => {
                        // Lee's `x / 0 = 0` and `x % 0 = x`; SMT leaves
                        // them open, so only literal divisors.
                        match b.parse::<u64>() {
                            Ok(k) if k > 0 => format!("({op} {a} {b})"),
                            _ => return self.smt_atom(e, false, sx),
                        }
                    }
                    _ => format!("({op} {a} {b})"),
                };
                return Some(s);
            }
        }
        match (name.as_str(), args.len()) {
            ("OfNat.ofNat", 3) => {
                let w = self.m.whnf(&args[1]).ok()?;
                if let Kind::Nat(n) = w.kind() {
                    return Some(n.to_string());
                }
                self.smt_atom(e, false, sx)
            }
            ("Nat.succ", 1) => Some(format!("(+ {} 1)", self.smt_nat(&args[0], sx)?)),
            ("Nat.zero", 0) => Some("0".into()),
            _ => self.smt_atom(e, false, sx),
        }
    }

    /// A `Bool` term in SMT-LIB.
    fn smt_bool(&mut self, e: &Expr, sx: &mut SmtCtx) -> Option<String> {
        let (h, args) = e.unfold_apps();
        let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
        Some(match (name.as_str(), args.len()) {
            ("Bool.true", 0) | ("true", 0) => "true".into(),
            ("Bool.false", 0) | ("false", 0) => "false".into(),
            ("and", 2) | ("or", 2) => {
                let a = self.smt_bool(&args[0], sx)?;
                let b = self.smt_bool(&args[1], sx)?;
                format!("({name} {a} {b})")
            }
            ("not", 1) => format!("(not {})", self.smt_bool(&args[0], sx)?),
            ("Nat.beq", 2) => {
                format!(
                    "(= {} {})",
                    self.smt_nat(&args[0], sx)?,
                    self.smt_nat(&args[1], sx)?
                )
            }
            ("Nat.ble", 2) => {
                format!(
                    "(<= {} {})",
                    self.smt_nat(&args[0], sx)?,
                    self.smt_nat(&args[1], sx)?
                )
            }
            _ => return self.smt_atom(e, true, sx),
        })
    }

    /// A term `smt` does not look into: a constant, the same for equal
    /// terms. Atoms may not mention bound variables.
    fn smt_atom(&mut self, e: &Expr, boolean: bool, sx: &mut SmtCtx) -> Option<String> {
        if e.bvar_range() > 0 {
            return None;
        }
        if let Some(n) = sx.atoms.get(e) {
            return Some(n.clone());
        }
        let n = format!("{}{}", if boolean { "b" } else { "x" }, sx.decls.len());
        sx.atoms.insert(e.clone(), n.clone());
        sx.decls.push((n.clone(), boolean));
        Some(n)
    }

    /// A proof of `∀ a, Sat.evalF a f = false` for a closed formula `f`,
    /// from a certificate the solver finds; `who` names the tactic in
    /// messages.
    fn sat_refute(
        &mut self,
        f: &Expr,
        given: Option<Vec<Vec<i32>>>,
        shown: Option<usize>,
        who: &str,
        pos: Pos,
    ) -> EResult<Expr> {
        let f = f.clone();
        // Read the formula as data. The definitions this unfolds are added
        // to the declaration's `unfolding` (as `unfold` does), so that the
        // kernel can check that `F` reduces to the literal formula.
        let precomputed = given.is_some();
        if precomputed {
            // `Sat.tseitin` joins clause lists with `++`: the kernel reduces
            // it to the given clauses.
            let app: Name = "List.append".into();
            if !self.m.unfold.contains(&app) {
                self.m.unfold.push(app.clone());
            }
            self.st.tac_unfold.borrow_mut().push(app);
        }
        let clauses = match given {
            Some(c) => Some(c),
            None => self.read_logged(|s| s.read_cnf(&f)),
        };
        let Some(clauses) = clauses else {
            return err(pos, format!("`{who}`: could not evaluate the formula"));
        };
        let nvars = clauses
            .iter()
            .flatten()
            .map(|l| l.unsigned_abs() as usize)
            .max()
            .unwrap_or(0);
        let cert = match crate::sat::solve(nvars, &clauses, 200_000) {
            crate::sat::Outcome::Unsat(p) => p,
            crate::sat::Outcome::Sat(m) => {
                let model: Vec<String> = m
                    .iter()
                    .enumerate()
                    .take(shown.unwrap_or(usize::MAX))
                    .map(|(v, b)| format!("{v} ↦ {b}"))
                    .collect();
                return err(
                    pos,
                    format!("`{who}`: the formula is satisfiable: {}", model.join(", ")),
                );
            }
            crate::sat::Outcome::Unknown => {
                return err(pos, format!("`{who}`: the solver gave up"))
            }
        };
        let Some(cert) = crate::sat::hinted(&clauses, nvars, &cert) else {
            return err(
                pos,
                format!("`{who}`: internal error: a learned clause is not RUP"),
            );
        };
        if std::env::var("LEE_SATDEBUG").is_ok() {
            let hints: usize = cert.iter().map(|(_, h)| h.len()).sum();
            eprintln!(
                "sat_decide: {nvars} variables, {} clauses, {} certificate clauses, {hints} hints",
                clauses.len(),
                cert.len()
            );
        }
        // The formula as literal data (`F` reduces to it, which the kernel
        // checks once) and the certificate, as terms.
        let c = |n: &str| Expr::cnst(n.into(), vec![]);
        let nat = |k: u64| Expr::nat(lee_core::bignum::BigNat::from_u64(k));
        let list_ty = |ty: Expr| Expr::app(Expr::cnst("List".into(), vec![Level::Zero]), ty);
        let list = |ty: &Expr, xs: Vec<Expr>| {
            let mut e = Expr::app(Expr::cnst("List.nil".into(), vec![Level::Zero]), ty.clone());
            for x in xs.into_iter().rev() {
                e = Expr::apps(
                    Expr::cnst("List.cons".into(), vec![Level::Zero]),
                    [ty.clone(), x, e],
                );
            }
            e
        };
        let lit = |l: i32| {
            Expr::apps(
                c("Sat.Lit.mk"),
                [
                    nat((l.unsigned_abs() - 1) as u64),
                    c(if l > 0 { "Bool.true" } else { "Bool.false" }),
                ],
            )
        };
        let lit_ty = c("Sat.Lit");
        let clause_ty = list_ty(lit_ty.clone());
        let hints_ty = list_ty(c("Nat"));
        let clause = |cl: &[i32]| list(&lit_ty, cl.iter().map(|&l| lit(l)).collect());
        let f_lit = list(&clause_ty, clauses.iter().map(|cl| clause(cl)).collect());
        let pair_ty = Expr::apps(
            Expr::cnst("Prod".into(), vec![Level::Zero, Level::Zero]),
            [clause_ty.clone(), hints_ty.clone()],
        );
        let p = list(
            &pair_ty,
            cert.iter()
                .map(|(cl, hs)| {
                    Expr::apps(
                        Expr::cnst("Prod.mk".into(), vec![Level::Zero, Level::Zero]),
                        [
                            clause_ty.clone(),
                            hints_ty.clone(),
                            clause(cl),
                            list(&c("Nat"), hs.iter().map(|&h| nat(h as u64)).collect()),
                        ],
                    )
                })
                .collect(),
        );
        let fuel = nat(nvars as u64 + 1);
        let check = self.mk_app_const(
            "Sat.checkH",
            vec![],
            vec![fuel.clone(), f_lit.clone(), p.clone()],
        );
        let check_ty = self.mk_app_const(
            "Eq",
            vec![Level::succ(Level::Zero)],
            vec![c("Bool"), check.clone(), c("Bool.true")],
        );
        // `decide` without evaluating here: the kernel evaluates `checkH`
        // when it checks the proof (much faster than the elaborator's
        // reduction), and rejects the declaration if it is not `true`.
        let inst = self.mk_app_const("Bool.decEq", vec![], vec![check.clone(), c("Bool.true")]);
        let refl = self.mk_app_const(
            "Eq.refl",
            vec![Level::succ(Level::Zero)],
            vec![c("Bool"), c("Bool.true")],
        );
        let proof = self.mk_app_const("of_decide_eq_true", vec![], vec![check_ty, inst, refl]);
        // `F` reduces to the literal formula: checked argument to argument
        // first, so the unifier does not unfold `evalF` around them.
        let t0 = std::time::Instant::now();
        // With clauses computed here (`bool_decide`), the kernel alone checks
        // that `f` reduces to them: the elaborator's reduction has no cache
        // and is slow on shared subterms.
        let same = precomputed || self.defeq(&f, &f_lit, pos)?;
        if std::env::var("LEE_SATDEBUG").is_ok() {
            eprintln!("sat_decide: F ≡ F' took {:?}", t0.elapsed());
        }
        if !same {
            return err(
                pos,
                format!("`{who}`: internal error: the formula did not reduce"),
            );
        }
        // `∀ a, evalF a F = false`: the checked formula is `F'`, to which
        // `F` reduces.
        let h = self.mk_app_const("Sat.unsatH", vec![], vec![fuel, f_lit.clone(), p, proof]);
        let list_lit = list_ty(clause_ty.clone());
        let refl = self.mk_app_const(
            "Eq.refl",
            vec![Level::succ(Level::Zero)],
            vec![list_lit, f_lit.clone()],
        );
        Ok(self.mk_app_const("Sat.unsat_of_eq", vec![], vec![f, f_lit, refl, h]))
    }

    /// Runs `read` with every definition unfolding; the definitions it
    /// unfolds are added to the declaration's `unfolding` (as `unfold`
    /// does), so that the kernel can redo the reduction.
    fn read_logged<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> T {
        let saved = std::mem::replace(&mut self.m.unfold_all, true);
        self.m.unfold_log.borrow_mut().clear();
        let r = read(self);
        self.m.unfold_all = saved;
        let used: Vec<Name> = std::mem::take(&mut *self.m.unfold_log.borrow_mut());
        for n in used {
            if !self.m.unfold.contains(&n) {
                self.m.unfold.push(n.clone());
            }
            self.st.tac_unfold.borrow_mut().push(n);
        }
        r
    }

    /// A `Sat.BExp` term as data.
    fn read_bexp(&mut self, e: &Expr) -> Option<BExp> {
        let w = self.m.whnf(e).ok()?;
        let (h, args) = w.unfold_apps();
        let name = h.const_name()?.to_string();
        let nat = |s: &mut Self, x: &Expr| -> Option<u64> {
            let w = s.m.whnf(x).ok()?;
            match w.kind() {
                Kind::Nat(n) => n.to_u64(),
                _ => None,
            }
        };
        Some(match (name.as_str(), args.len()) {
            ("Sat.BExp.var", 1) => BExp::Var(nat(self, &args[0])?),
            ("Sat.BExp.const", 1) => {
                let b = self.m.whnf(&args[0]).ok()?;
                BExp::Const(b.const_name().map(|n| &**n) == Some("Bool.true"))
            }
            ("Sat.BExp.not", 1) => BExp::Not(Box::new(self.read_bexp(&args[0])?)),
            ("Sat.BExp.and", 2) | ("Sat.BExp.or", 2) | ("Sat.BExp.xor", 2) => {
                let x = Box::new(self.read_bexp(&args[0])?);
                let y = Box::new(self.read_bexp(&args[1])?);
                match name.as_str() {
                    "Sat.BExp.and" => BExp::And(x, y),
                    "Sat.BExp.or" => BExp::Or(x, y),
                    _ => BExp::Xor(x, y),
                }
            }
            _ => return None,
        })
    }

    /// A formula `List (List Sat.Lit)` as clauses of signed literals.
    fn read_cnf(&mut self, f: &Expr) -> Option<Vec<Vec<i32>>> {
        let mut out = Vec::new();
        for c in self.read_list(f)? {
            let mut cl = Vec::new();
            for l in self.read_list(&c)? {
                let w = self.m.whnf(&l).ok()?;
                let (h, args) = w.unfold_apps();
                if h.const_name().map(|n| &**n) != Some("Sat.Lit.mk") || args.len() != 2 {
                    return None;
                }
                let v = self.m.whnf(&args[0]).ok()?;
                let Kind::Nat(v) = v.kind() else { return None };
                let v = i32::try_from(v.to_u64()?).ok()?.checked_add(1)?;
                let b = self.m.whnf(&args[1]).ok()?;
                cl.push(match b.const_name().map(|n| &**n) {
                    Some("Bool.true") => v,
                    Some("Bool.false") => -v,
                    _ => return None,
                });
            }
            out.push(cl);
        }
        Some(out)
    }

    fn read_list(&mut self, e: &Expr) -> Option<Vec<Expr>> {
        let mut out = Vec::new();
        let mut cur = e.clone();
        loop {
            let w = self.m.whnf(&cur).ok()?;
            let (h, args) = w.unfold_apps();
            match (h.const_name().map(|n| n.to_string()).as_deref(), args.len()) {
                (Some("List.nil"), 1) => return Some(out),
                (Some("List.cons"), 3) => {
                    out.push(args[1].clone());
                    cur = args[2].clone();
                }
                _ => return None,
            }
        }
    }

    fn tac_decide(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        let p = self.goal_ty(g);
        let dty = self.mk_app_const("Decidable", vec![], vec![p.clone()]);
        let live = self.m.live.clone();
        let Some(inst) = self.synth(&dty, &live, 0, pos)? else {
            return err(
                pos,
                format!("`decide`: no `Decidable` instance for `{}`", self.show(&p)),
            );
        };
        let d = self.mk_app_const("Decidable.decide", vec![], vec![p.clone(), inst.clone()]);
        let mut w = self.whnf(&d, pos)?;
        let is_bool = |w: &Expr| {
            matches!(
                w.const_name().map(|n| &**n),
                Some("Bool.true") | Some("Bool.false")
            )
        };
        if !is_bool(&w) {
            // As in Lean, every definition unfolds (and the declaration
            // records which, for the kernel).
            if let Ok(w2) = self.read_logged(|s| s.whnf(&d, pos)) {
                w = w2;
            }
        }
        match w.const_name().map(|n| n.to_string()).as_deref() {
            Some("Bool.true") => {}
            Some("Bool.false") => return err(pos, "`decide`: the proposition is false"),
            _ => {
                return err(
                    pos,
                    format!(
                        "`decide`: could not evaluate the instance (got `{}`)",
                        self.show(&w)
                    ),
                )
            }
        }
        let refl = self.mk_app_const(
            "Eq.refl",
            vec![Level::succ(Level::Zero)],
            vec![
                Expr::cnst("Bool".into(), vec![]),
                Expr::cnst("Bool.true".into(), vec![]),
            ],
        );
        let v = self.mk_app_const("of_decide_eq_true", vec![], vec![p, inst, refl]);
        self.close(g, &v, pos)
    }

    fn tac_contradiction(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        let gty = self.goal_ty(g);
        let glevel = merr(pos, self.m.sort_level(&gty))?;
        let hyps: Vec<u64> = g.live.iter().rev().copied().collect();
        for id in &hyps {
            let hty = self.m.instantiate(&self.m.locals[id].ty.clone());
            let w = self.whnf(&hty, pos)?;
            if w.const_name().map(|n| &**n) == Some("False") {
                let v = self.mk_app_const("False.elim", vec![glevel], vec![gty, Expr::fvar(*id)]);
                return self.close(g, &v, pos);
            }
            // ¬p with p a hypothesis, or ¬(a = a).
            if let Kind::Pi(_, p, body) = w.kind() {
                if !body.is_closed() {
                    continue;
                }
                let bw = self.whnf(body, pos)?;
                if bw.const_name().map(|n| &**n) != Some("False") {
                    continue;
                }
                for id2 in &hyps {
                    let t2 = self.m.locals[id2].ty.clone();
                    let mk = self.m.mark();
                    if self.defeq(&t2, p, pos)? {
                        let pf = Expr::app(Expr::fvar(*id), Expr::fvar(*id2));
                        let v = self.mk_app_const("False.elim", vec![glevel], vec![gty, pf]);
                        return self.close(g, &v, pos);
                    }
                    self.m.rollback(mk);
                }
                let pw = self.whnf(p, pos)?;
                let (ph, pargs) = pw.unfold_apps();
                if ph.const_name().map(|n| &**n) == Some("Eq") && pargs.len() == 3 {
                    let mk = self.m.mark();
                    if self.defeq(&pargs[1], &pargs[2], pos)? {
                        let Kind::Const(_, ls) = ph.kind() else {
                            unreachable!()
                        };
                        let refl = Expr::apps(
                            Expr::cnst("Eq.refl".into(), ls.to_vec()),
                            [pargs[0].clone(), pargs[1].clone()],
                        );
                        let pf = Expr::app(Expr::fvar(*id), refl);
                        let v = self.mk_app_const("False.elim", vec![glevel], vec![gty, pf]);
                        return self.close(g, &v, pos);
                    }
                    self.m.rollback(mk);
                }
            }
            // An equation between different constructors.
            let (h, args) = w.unfold_apps();
            if h.const_name().map(|n| &**n) == Some("Eq") && args.len() == 3 {
                let a = nat_lit_to_ctor(&self.whnf(&args[1], pos)?);
                let b = nat_lit_to_ctor(&self.whnf(&args[2], pos)?);
                let ca = a.head().const_name().cloned();
                let cb = b.head().const_name().cloned();
                let is_ctor = |s: &Self, n: &Option<Name>| {
                    n.as_ref()
                        .and_then(|n| s.st.env.get(n))
                        .map(|d| matches!(d.kind, DeclKind::Ctor { .. }))
                        .unwrap_or(false)
                };
                if is_ctor(self, &ca) && is_ctor(self, &cb) && ca != cb {
                    let mk = self.m.mark();
                    let name = format!("h✝c{id}");
                    self.scope.push((name.clone(), Expr::fvar(*id)));
                    let m = ast::Expr {
                        pos,
                        kind: ast::ExprKind::Match(vec![ident(&name, pos)], None, vec![]),
                    };
                    let r = self.check(&m, &gty);
                    self.scope.pop();
                    match r {
                        Ok(v) => return self.close(g, &v, pos),
                        Err(_) => self.m.rollback(mk),
                    }
                }
            }
        }
        err(pos, "`contradiction`: no contradictory hypotheses")
    }

    /// Elaborates a `match` whose arms are `TacHole`s against the goal and
    /// returns the goals of the arms that were reached, with their arm.
    fn match_goals(&mut self, g: &Goal, m: &ast::Expr, pos: Pos) -> EResult<Vec<(usize, Goal)>> {
        let gty = self.goal_ty(g);
        let saved = self.tac_holes.replace(Vec::new());
        let red = std::mem::replace(&mut self.allow_redundant, true);
        let r = self.check(m, &gty);
        self.allow_redundant = red;
        let holes = std::mem::replace(&mut self.tac_holes, saved).unwrap_or_default();
        let v = r?;
        self.synthesize(false)?;
        self.close(g, &v, pos)?;
        Ok(holes
            .into_iter()
            .filter_map(|(tag, g)| tag.map(|t| (t, g)))
            .collect())
    }

    fn ind_of_term(&mut self, e: &ast::Expr, pos: Pos) -> EResult<(Name, Vec<Name>)> {
        let (_, ty) = self.elab(e, None)?;
        self.synthesize(false)?;
        let ty = self.m.instantiate(&ty);
        let w = self.whnf(&ty, pos)?;
        let Some(ind) = w.head().const_name().cloned() else {
            return err(
                pos,
                format!("cannot do cases on a value of type `{}`", self.show(&ty)),
            );
        };
        let Some(DeclKind::Inductive { ctors, .. }) = self.st.env.get(&ind).map(|d| d.kind.clone())
        else {
            return err(pos, format!("`{ind}` is not an inductive type"));
        };
        Ok((ind, ctors))
    }

    fn tac_cases(
        &mut self,
        g: &Goal,
        e: &ast::Expr,
        alts: &[TacAlt],
        pos: Pos,
    ) -> EResult<Vec<Goal>> {
        let mk = self.m.mark();
        let (_, ctors) = self.ind_of_term(e, pos)?;
        self.m.rollback(mk);
        self.enter(g);
        let short = |c: &Name| c.rsplit('.').next().unwrap_or(c).to_string();
        for a in alts {
            if !ctors
                .iter()
                .any(|c| short(c) == a.ctor.trim_start_matches('@'))
            {
                return err(a.pos, format!("unknown constructor `{}`", a.ctor));
            }
        }
        let mut arms = Vec::new();
        for (i, c) in ctors.iter().enumerate() {
            let nf = self.explicit_fields(c);
            let alt = alts
                .iter()
                .find(|a| a.ctor.trim_start_matches('@') == short(c));
            let pats: Vec<Pattern> = (0..nf)
                .map(|k| match alt.and_then(|a| a.names.get(k)) {
                    Some(n) if n != "_" => Pattern::Var(n.clone(), pos),
                    _ => Pattern::Wild(pos),
                })
                .collect();
            arms.push(ast::Arm {
                pats: vec![Pattern::Ctor(c.to_string(), pats, pos)],
                rhs: ast::Expr {
                    pos,
                    kind: ast::ExprKind::TacHole(i),
                },
                pos,
            });
        }
        let m = ast::Expr {
            pos,
            kind: ast::ExprKind::Match(vec![e.clone()], None, arms),
        };
        let gs = self.match_goals(g, &m, pos)?;
        let mut out = Vec::new();
        for (i, ng) in gs {
            let alt = alts
                .iter()
                .find(|a| a.ctor.trim_start_matches('@') == short(&ctors[i]));
            match alt {
                Some(a) => {
                    let mut sub = vec![ng];
                    self.run_tacs(&a.tacs, &mut sub)?;
                    if !sub.is_empty() {
                        return err(a.pos, format!("unsolved goals\n{}", self.show_goals(&sub)));
                    }
                }
                None => out.push(ng),
            }
        }
        Ok(out)
    }

    /// rcases patterns: alternatives at the top split the constructors;
    /// nested alternatives are done afterwards on a fresh name.
    fn tac_obtain(&mut self, g: &Goal, p: &RPat, e: &ast::Expr, pos: Pos) -> EResult<Vec<Goal>> {
        let mut later: Vec<(String, RPat)> = Vec::new();
        let mut counter = 0usize;
        let arms: Vec<ast::Arm> = match p {
            RPat::Alts(ps) => {
                let mk = self.m.mark();
                let (_, ctors) = self.ind_of_term(e, pos)?;
                self.m.rollback(mk);
                self.enter(g);
                // More alternatives than constructors: the rest nest in the
                // last constructor (`a | b | c` on `p ∨ q ∨ r`).
                let nested;
                let ps: &[RPat] = if ps.len() > ctors.len() && !ctors.is_empty() {
                    let k = ctors.len() - 1;
                    let mut v = ps[..k].to_vec();
                    v.push(RPat::Alts(ps[k..].to_vec()));
                    nested = v;
                    &nested
                } else {
                    ps
                };
                if ps.len() != ctors.len() {
                    return err(
                        pos,
                        format!("{} alternatives for {} constructors", ps.len(), ctors.len()),
                    );
                }
                let mut arms = Vec::new();
                for (i, (c, q)) in ctors.iter().zip(ps).enumerate() {
                    let nf = self.explicit_fields(c);
                    let subs = match q {
                        RPat::Tuple(items) if items.len() == nf && nf != 1 => items
                            .iter()
                            .map(|it| lower_rpat(it, &mut later, &mut counter, pos))
                            .collect(),
                        _ => vec![lower_rpat(q, &mut later, &mut counter, pos)],
                    };
                    arms.push(ast::Arm {
                        pats: vec![Pattern::Ctor(c.to_string(), subs, pos)],
                        rhs: ast::Expr {
                            pos,
                            kind: ast::ExprKind::TacHole(i),
                        },
                        pos,
                    });
                }
                arms
            }
            _ => vec![ast::Arm {
                pats: vec![lower_rpat(p, &mut later, &mut counter, pos)],
                rhs: ast::Expr {
                    pos,
                    kind: ast::ExprKind::TacHole(0),
                },
                pos,
            }],
        };
        let m = ast::Expr {
            pos,
            kind: ast::ExprKind::Match(vec![e.clone()], None, arms),
        };
        let gs = self.match_goals(g, &m, pos)?;
        let mut out = Vec::new();
        for (_, ng) in gs {
            // `h : (fun c => p c) w` (a field of `Exists.intro`) as `p w`.
            for id in &ng.live {
                let ty = self.m.instantiate(&self.m.locals[id].ty);
                if matches!(ty.head().kind(), Kind::Lam(..)) {
                    if let Some(l) = self.m.locals.get_mut(id) {
                        l.ty = head_beta(&ty);
                    }
                }
            }
            let mut cur = vec![ng];
            for (n, q) in &later {
                let mut next = Vec::new();
                for g2 in cur {
                    // The name may be absent in this branch (another alternative).
                    if !g2.scope.iter().any(|(m, _)| m == n) {
                        next.push(g2);
                        continue;
                    }
                    self.enter(&g2);
                    next.extend(self.tac_obtain(&g2, q, &ident(n, pos), pos)?);
                }
                cur = next;
            }
            out.extend(cur);
        }
        Ok(out)
    }

    fn explicit_fields(&self, c: &Name) -> usize {
        let Some(d) = self.st.env.get(c) else {
            return 0;
        };
        let DeclKind::Ctor { nparams, .. } = d.kind else {
            return 0;
        };
        let mut t = d.ty.clone();
        let mut i = 0;
        let mut n = 0;
        while let Kind::Pi(b, _, body) = t.kind() {
            if i >= nparams && b.info == BinderInfo::Default {
                n += 1;
            }
            i += 1;
            t = body.clone();
        }
        n
    }

    fn tac_induction(
        &mut self,
        g: &Goal,
        xname: &str,
        alts: &[TacAlt],
        pos: Pos,
    ) -> EResult<Vec<Goal>> {
        let Some(x) = self.lookup_hyp(xname) else {
            return err(pos, format!("unknown variable `{xname}`"));
        };
        let xid = Meta::fvar_id(&x);
        let xty = self.m.instantiate(&self.m.locals[&xid].ty.clone());
        let w = self.whnf(&xty, pos)?;
        let (h, args) = w.unfold_apps();
        let Kind::Const(ind, ind_ls) = h.kind() else {
            return err(
                pos,
                format!(
                    "cannot do induction on a value of type `{}`",
                    self.show(&xty)
                ),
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
            return err(pos, format!("`{ind}` is not an inductive type"));
        };
        let rec_name: Name = format!("{ind}.rec").into();
        let Some(rd) = self.st.env.get(&rec_name).cloned() else {
            return err(pos, format!("`{rec_name}` does not exist"));
        };
        let DeclKind::Rec {
            nmotives, nminors, ..
        } = rd.kind
        else {
            unreachable!()
        };
        if nmotives != 1 {
            return err(
                pos,
                "`induction` on a mutual or nested type: use `match` and recursion",
            );
        }
        let short = |c: &Name| c.rsplit('.').next().unwrap_or(c).to_string();
        for a in alts {
            if !ctors
                .iter()
                .any(|c| short(c) == a.ctor.trim_start_matches('@'))
            {
                return err(a.pos, format!("unknown constructor `{}`", a.ctor));
            }
        }
        let ps: Vec<Expr> = args[..nparams].to_vec();
        let is: Vec<Expr> = args[nparams..nparams + nindices].to_vec();
        let mut is_ids = Vec::new();
        for i in &is {
            match i.kind() {
                Kind::FVar(id) if !is_ids.contains(id) && self.m.locals[id].val.is_none() => {
                    is_ids.push(*id)
                }
                _ => return err(
                    pos,
                    "`induction`: the indices must be distinct variables (use `cases` or `match`)",
                ),
            }
        }
        // Reverted: the locals after the first generalized one that depend on them.
        let mut gen: Vec<u64> = is_ids.clone();
        gen.push(xid);
        let start = g
            .live
            .iter()
            .position(|id| gen.contains(id))
            .unwrap_or(g.live.len());
        let mut deps: Vec<u64> = Vec::new();
        for id in &g.live[start..] {
            if gen.contains(id) {
                continue;
            }
            let d = &self.m.locals[id];
            let ty = self.m.instantiate(&d.ty);
            if gen.iter().chain(deps.iter()).any(|v| ty.mentions_fvar(*v)) {
                if d.val.is_some() {
                    return err(pos, format!("cannot revert the let-bound `{}`", d.name));
                }
                deps.push(*id);
            }
        }
        let gty = self.goal_ty(g);
        let dep_fv: Vec<Expr> = deps.iter().map(|i| Expr::fvar(*i)).collect();
        let body_ty = self.m.mk_pi(&dep_fv, gty);
        let level = merr(pos, self.m.sort_level(&body_ty))?;
        let mut motive_xs: Vec<Expr> = is_ids.iter().map(|i| Expr::fvar(*i)).collect();
        motive_xs.push(x.clone());
        let motive = self.m.mk_motive(&motive_xs, body_ty);
        let mut ls = Vec::new();
        if rd.lparams.len() > ind_ls.len() {
            ls.push(level);
        } else if !self.m.level_eq(&level, &Level::Zero) {
            return err(pos, format!("`{ind}` only eliminates into `Prop`"));
        }
        ls.extend(ind_ls.iter().cloned());
        let mut rty = rd.ty.instantiate_levels(&rd.lparams, &ls);
        for v in ps.iter().chain(std::iter::once(&motive)) {
            let Kind::Pi(_, _, b) = rty.kind() else {
                unreachable!()
            };
            rty = b.instantiate1(v);
        }
        // The context of the new goals: without the generalized locals.
        let base_live: Vec<u64> = g
            .live
            .iter()
            .copied()
            .filter(|i| !gen.contains(i) && !deps.contains(i))
            .collect();
        let base_scope: Vec<(String, Expr)> = g
            .scope
            .iter()
            .filter(|(_, v)| match v.kind() {
                Kind::FVar(i) => !gen.contains(i) && !deps.contains(i),
                _ => true,
            })
            .cloned()
            .collect();
        let mut minors = Vec::new();
        let mut new_goals = Vec::new();
        #[allow(clippy::needless_range_loop)]
        for k in 0..nminors {
            let Kind::Pi(_, mty, rest) = rty.kind() else {
                unreachable!()
            };
            let (mty, rest) = (mty.clone(), rest.clone());
            self.m.live = base_live.clone();
            self.scope = base_scope.clone();
            let alt = alts
                .iter()
                .find(|a| a.ctor.trim_start_matches('@') == short(&ctors[k]));
            let mut t = mty;
            let mut xs = Vec::new();
            let mut j = 0;
            while let Kind::Pi(b, d, body) = t.kind() {
                let d = nat_pretty(&self.clean(d));
                // As with `cases`, the names are for the explicit fields
                // (and the induction hypotheses); implicit fields stay
                // inaccessible.
                let explicit =
                    b.info == BinderInfo::Default || alt.is_some_and(|a| a.ctor.starts_with('@'));
                let user = if explicit {
                    alt.and_then(|a| a.names.get(j)).filter(|n| *n != "_")
                } else {
                    None
                };
                let name = match user {
                    Some(n) => n.clone(),
                    None => b.name.to_string(),
                };
                // `Exists.intro w h`: `h : (fun c => p c) w` as `p w`.
                let d = head_beta(&self.m.instantiate(&d));
                let v = self.m.push_local(&name, d, None, BinderInfo::Default);
                if user.is_some() {
                    self.scope.push((name, v.clone()));
                }
                t = body.instantiate1(&v);
                xs.push(v);
                if explicit {
                    j += 1;
                }
            }
            // `motive is (c …)` reduces to `Π deps, goal`: introduce deps.
            let mut t = nat_pretty(&self.clean(&t));
            for id in &deps {
                let w = t.clone();
                let Kind::Pi(_, d, body) = w.kind() else {
                    break;
                };
                // The name the user sees (a pattern may have bound it).
                let n = g
                    .scope
                    .iter()
                    .rev()
                    .find(|(_, e)| matches!(e.kind(), Kind::FVar(i) if i == id))
                    .map(|(n, _)| n.clone())
                    .unwrap_or_else(|| self.m.locals[id].name.to_string());
                let v = self.push_scope_local(&n, d.clone(), None, BinderInfo::Default);
                t = nat_pretty(&head_beta(&body.instantiate1(&v)));
                xs.push(v);
            }
            let ng = self.new_goal(t);
            minors.push(self.m.mk_lam(&xs, ng.hole.clone()));
            new_goals.push((k, ng));
            rty = rest.instantiate1(minors.last().unwrap());
        }
        self.enter(g);
        let mut v = Expr::apps(
            Expr::cnst(rec_name, ls),
            ps.into_iter().chain(std::iter::once(motive)).chain(minors),
        );
        v = Expr::apps(v, is);
        v = Expr::app(v, x);
        v = Expr::apps(v, dep_fv);
        self.close(g, &v, pos)?;
        let mut out = Vec::new();
        for (k, ng) in new_goals {
            match alts
                .iter()
                .find(|a| a.ctor.trim_start_matches('@') == short(&ctors[k]))
            {
                Some(a) => {
                    let mut sub = vec![ng];
                    self.run_tacs(&a.tacs, &mut sub)?;
                    if !sub.is_empty() {
                        return err(a.pos, format!("unsolved goals\n{}", self.show_goals(&sub)));
                    }
                }
                None => out.push(ng),
            }
        }
        Ok(out)
    }

    fn revert1(&mut self, g: &Goal, n: &str, pos: Pos) -> EResult<Goal> {
        let Some(x) = self.lookup_hyp(n) else {
            return err(pos, format!("unknown hypothesis `{n}`"));
        };
        let id = Meta::fvar_id(&x);
        let start = g.live.iter().position(|i| *i == id).unwrap_or(g.live.len());
        let mut rev = vec![id];
        for i in &g.live[start + 1..] {
            let ty = self.m.instantiate(&self.m.locals[i].ty);
            if rev.iter().any(|r| ty.mentions_fvar(*r)) {
                rev.push(*i);
            }
        }
        let fvs: Vec<Expr> = rev.iter().map(|i| Expr::fvar(*i)).collect();
        let gty = self.goal_ty(g);
        let t = self.m.mk_pi(&fvs, gty);
        self.m.live.retain(|i| !rev.contains(i));
        self.scope.retain(|(_, v)| !fvs.contains(v));
        let ng = self.new_goal(t);
        self.close(g, &Expr::apps(ng.hole.clone(), fvs), pos)?;
        Ok(ng)
    }

    // ---- rewriting ------------------------------------------------------

    /// The equation of a rewrite rule: (lhs, rhs, proof of lhs = rhs, type).
    fn rule_eq(
        &mut self,
        r: &ast::RwRule,
        pos: Pos,
    ) -> EResult<(Expr, Expr, Expr, Expr, Vec<Expr>)> {
        let (mut v, ty) = self.elab(&r.e, None)?;
        self.synthesize(false)?;
        let mut ty = self.m.instantiate(&ty);
        let mut insts = Vec::new();
        let mut premises = Vec::new();
        loop {
            ty = head_beta(&ty);
            // `let x := v; …` (a `def` equation for an `x@p` pattern).
            if let Kind::Let(_, _, val, body) = ty.kind() {
                ty = body.instantiate1(val);
                continue;
            }
            let (h, args) = ty.unfold_apps();
            if h.const_name().map(|n| &**n) == Some("Eq") && args.len() == 3 {
                break;
            }
            if h.const_name().map(|n| &**n) == Some("Iff") && args.len() == 2 {
                if self.st.env.get("propext").is_none() {
                    // Usable on a whole goal or hypothesis: keep the `↔`.
                    self.rw_iff = true;
                    let prop = Expr::sort(Level::Zero);
                    return Ok((args[0].clone(), args[1].clone(), v, prop, premises));
                }
                v = self.mk_app_const("propext", vec![], vec![args[0].clone(), args[1].clone(), v]);
                ty = self.mk_app_const(
                    "Eq",
                    vec![Level::succ(Level::Zero)],
                    vec![Expr::sort(Level::Zero), args[0].clone(), args[1].clone()],
                );
                break;
            }
            // In `simp`, a proof of `p` rewrites `p` to `True`, and one of
            // `¬p` rewrites `p` to `False` (as in Lean).
            if self.rw_discharge && premises.is_empty() {
                let (nh, nargs) = ty.unfold_apps();
                let neg = nh.const_name().map(|n| &**n) == Some("Not") && nargs.len() == 1;
                let p_t = if neg { nargs[0].clone() } else { ty.clone() };
                let w0 = self.whnf(&ty, pos)?;
                if neg || (!matches!(w0.kind(), Kind::Pi(..)) && self.is_prop(&ty)) {
                    let b = lee_core::expr::Binder::new("_");
                    let (rhs, mp, mpr) = if neg {
                        let fls = Expr::cnst("False".into(), vec![]);
                        let elim = self.mk_app_const(
                            "False.elim",
                            vec![Level::Zero],
                            vec![p_t.clone(), Expr::bvar(0)],
                        );
                        (fls.clone(), v.clone(), Expr::lam(b.clone(), fls, elim))
                    } else {
                        let tru = Expr::cnst("True".into(), vec![]);
                        (
                            tru.clone(),
                            Expr::lam(
                                b.clone(),
                                p_t.clone(),
                                Expr::cnst("True.intro".into(), vec![]),
                            ),
                            Expr::lam(b.clone(), tru, v.clone()),
                        )
                    };
                    v = self.mk_app_const(
                        "Iff.intro",
                        vec![],
                        vec![p_t.clone(), rhs.clone(), mp, mpr],
                    );
                    ty = self.mk_app_const("Iff", vec![], vec![p_t, rhs]);
                    continue;
                }
            }
            let w = self.whnf(&ty, pos)?;
            match w.kind() {
                Kind::Pi(b, d, body) => {
                    if b.info == BinderInfo::Instance {
                        // Solved by the instance search once the match
                        // has fixed the arguments it depends on.
                        let m = self.m.new_mvar(d.clone(), MOrigin::Instance);
                        self.pending_inst.push(crate::elab::PendingInst {
                            hole: m.clone(),
                            ty: d.clone(),
                            ctx: self.m.live.clone(),
                            pos,
                        });
                        insts.push((m.clone(), d.clone()));
                        v = Expr::app(v, m.clone());
                        ty = body.instantiate1(&m);
                        continue;
                    }
                    let m = self.m.new_mvar(d.clone(), MOrigin::Natural);
                    {
                        premises.push(m.clone());
                    }
                    v = Expr::app(v, m.clone());
                    ty = body.instantiate1(&m);
                }
                _ => {
                    return err(
                        pos,
                        format!("`rw`: `{}` is not an equation", self.show(&ty)),
                    )
                }
            }
        }
        let (_, args) = ty.unfold_apps();
        let (alpha, mut lhs, mut rhs) = (args[0].clone(), args[1].clone(), args[2].clone());
        if r.rev {
            let Kind::Const(_, ls) = ty.head().kind() else {
                unreachable!()
            };
            v = Expr::apps(
                Expr::cnst("Eq.symm".into(), ls.to_vec()),
                [alpha.clone(), lhs.clone(), rhs.clone(), v],
            );
            std::mem::swap(&mut lhs, &mut rhs);
        }
        let _ = insts;
        Ok((lhs, rhs, v, alpha, premises))
    }

    /// Finds the first instance of `pat` in `e` (assigning its holes).
    /// As in Lean, the match first unfolds only reducible definitions
    /// (`abbrev`s), not those of the theorem's `unfolding` list; when that
    /// finds nothing, they unfold too.
    fn find_instance(&mut self, e: &Expr, pat: &Expr, pos: Pos) -> EResult<Option<Expr>> {
        if !self.m.unfold.is_empty() && !self.m.unfold_all {
            let saved = std::mem::take(&mut self.m.unfold);
            let r = self.find_instance_in(e, pat, pos);
            self.m.unfold = saved;
            if let Some(t) = r? {
                return Ok(Some(t));
            }
        }
        self.find_instance_in(e, pat, pos)
    }

    fn find_instance_in(&mut self, e: &Expr, pat: &Expr, pos: Pos) -> EResult<Option<Expr>> {
        let pat_i = self.m.instantiate(pat);
        let (ph, pargs) = pat_i.unfold_apps();
        if crate::meta::is_flex(&ph) {
            return err(pos, "`rw`: the pattern is a hole");
        }
        let mut stack = vec![e.clone()];
        while let Some(t) = stack.pop() {
            if t.is_closed() {
                let (th, targs) = t.unfold_apps();
                let same_head = match (th.kind(), ph.kind()) {
                    (Kind::Const(a, _), Kind::Const(b, _)) => a == b,
                    (Kind::FVar(a), Kind::FVar(b)) => a == b,
                    // A pattern `fun x => …` (with holes) against a lambda.
                    (Kind::Lam(..), Kind::Lam(..)) => true,
                    _ => th == ph,
                };
                if same_head && targs.len() == pargs.len() {
                    let mk = self.m.mark();
                    // Cheap matching (Lean's keyed matching is at instance
                    // transparency): a candidate that needs much
                    // computation does not match.
                    let saved = self.m.fuel_left();
                    let b = saved.min(RW_MATCH_BUDGET);
                    self.m.set_fuel(b);
                    let r = self.defeq(&t, pat, pos);
                    let used = b - self.m.fuel_left();
                    self.m.set_fuel(saved - used);
                    if let Ok(true) = r {
                        return Ok(Some(t));
                    }
                    self.m.rollback(mk);
                }
            }
            // Children, left to right (pushed in reverse).
            let mut kids = Vec::new();
            match t.kind() {
                Kind::App(f, a) => {
                    kids.push(f.clone());
                    kids.push(a.clone());
                }
                Kind::Lam(_, d, b) | Kind::Pi(_, d, b) => {
                    kids.push(d.clone());
                    kids.push(b.clone());
                }
                Kind::Let(_, t2, v, b) => {
                    kids.push(t2.clone());
                    kids.push(v.clone());
                    kids.push(b.clone());
                }
                Kind::Proj(_, _, x) => kids.push(x.clone()),
                _ => {}
            }
            for k in kids.into_iter().rev() {
                stack.push(k);
            }
        }
        Ok(None)
    }

    /// Rewrites the goal (or hypothesis `at`) with one rule. `None`: the
    /// goal was closed.
    fn rewrite(
        &mut self,
        g: &Goal,
        r: &ast::RwRule,
        at: Option<&str>,
        pos: Pos,
    ) -> EResult<Option<Goal>> {
        // `by` blocks in the rule whose goals wait on the match
        // (`rw [if_pos (by omega)]`) run once it is found; a failed rewrite
        // drops them.
        // A rule name that `open` brings in from several namespaces: the
        // one that rewrites (the goal is its expected type, in effect).
        if let ExprKind::Ident(n, ls) = &r.e.kind {
            if self.lookup_local(n).is_none() {
                let amb = self.st.ambiguous_open(n);
                if !amb.is_empty() {
                    let mut ok: Vec<ast::RwRule> = Vec::new();
                    for c in &amb {
                        let r2 = ast::RwRule {
                            rev: r.rev,
                            e: ast::Expr {
                                pos: r.e.pos,
                                kind: ExprKind::Ident(c.clone(), ls.clone()),
                            },
                        };
                        let mk = self.m.mark();
                        let (pi, pb, ps) = (
                            self.pending_inst.len(),
                            self.pending_by.len(),
                            self.rw_side.len(),
                        );
                        let res = self.rewrite(g, &r2, at, pos);
                        self.m.rollback(mk);
                        self.pending_inst.truncate(pi);
                        self.pending_by.truncate(pb);
                        self.rw_side.truncate(ps);
                        if res.is_ok() {
                            ok.push(r2);
                        }
                    }
                    if ok.len() == 1 {
                        return self.rewrite(g, &ok[0], at, pos);
                    }
                    if ok.len() > 1 {
                        let names: Vec<String> = ok
                            .iter()
                            .filter_map(|r| match &r.e.kind {
                                ExprKind::Ident(c, _) => Some(format!("`{c}`")),
                                _ => None,
                            })
                            .collect();
                        return err(
                            pos,
                            format!(
                                "ambiguous name `{n}`: it could be {}; write the full name",
                                names.join(" or ")
                            ),
                        );
                    }
                }
            }
        }
        let pb0 = self.pending_by.len();
        let out = self.rewrite_go(g, r, at, pos);
        if out.is_err() {
            self.pending_by.truncate(pb0);
        }
        out
    }

    fn rewrite_go(
        &mut self,
        g: &Goal,
        r: &ast::RwRule,
        at: Option<&str>,
        pos: Pos,
    ) -> EResult<Option<Goal>> {
        let pb0 = self.pending_by.len();
        // A definition name: unfold it.
        if let ast::ExprKind::Ident(n, _) = &r.e.kind {
            if self.lookup_local(n).is_none() {
                if let Some(full) = self.st.resolve_global(n) {
                    // Not a definition whose value is a proof of an
                    // equation (a class field such as `CommRing.add_comm`).
                    let is_eq = self.st.env.get(&full).is_some_and(|d| {
                        let mut t = d.ty.clone();
                        while let Kind::Pi(_, _, b) = t.kind() {
                            t = b.clone();
                        }
                        matches!(t.head().const_name().map(|c| &**c), Some("Eq" | "Iff"))
                    });
                    if !is_eq
                        && matches!(
                            self.st.env.get(&full).map(|d| &d.kind),
                            Some(DeclKind::Def { .. })
                        )
                    {
                        // A `def` by arms: one step with the first of its
                        // equations that applies, as Lean's `rw [f]`.
                        if !r.rev {
                            if let Some(eqs) = self.def_equations(&full, pos) {
                                if !self.m.unfold.contains(&full) {
                                    self.m.unfold.push(full.clone());
                                }
                                self.st.tac_unfold.borrow_mut().push(full.clone());
                                self.eq_defs.push(full.clone());
                                let ns0 = self.st.eq_ns.borrow().len();
                                if let Some(i) = full.rfind('.') {
                                    self.st.eq_ns.borrow_mut().push(full[..i].to_string());
                                }
                                for e in eqs {
                                    let mk = self.m.mark();
                                    self.enter(g);
                                    let rule = ast::RwRule { rev: false, e };
                                    match self.rewrite(g, &rule, at, pos) {
                                        Ok(x) => {
                                            self.eq_defs.pop();
                                            self.st.eq_ns.borrow_mut().truncate(ns0);
                                            return Ok(x);
                                        }
                                        Err(_) => self.m.rollback(mk),
                                    }
                                }
                                self.eq_defs.pop();
                                self.st.eq_ns.borrow_mut().truncate(ns0);
                                self.enter(g);
                            }
                        }
                        return self.unfold_in(g, n, at, pos).map(Some);
                    }
                }
            }
        }
        self.rw_iff = false;
        let mk0 = self.m.mark();
        let side0 = self.rw_side.len();
        let (lhs, rhs, heq, alpha, premises) = self.rule_eq(r, pos)?;
        let iff = std::mem::replace(&mut self.rw_iff, false);
        let (target, hyp) = match at {
            Some(h) => {
                let Some(x) = self.lookup_hyp(h) else {
                    return err(pos, format!("unknown hypothesis `{h}`"));
                };
                let t = self
                    .m
                    .instantiate(&self.m.locals[&Meta::fvar_id(&x)].ty.clone());
                (t, Some(x))
            }
            None => (self.goal_ty(g), None),
        };
        // Retrying (`rw_mask`): proof arguments in the target become locals
        // `p✝`, so the rule is neither matched nor rewritten inside a proof
        // (whose type would then change); they are put back afterwards.
        let mut masks: Vec<(Expr, Expr)> = Vec::new();
        let search = if self.rw_mask {
            let t = self.mask_proofs(&target, &mut masks);
            if masks.is_empty() {
                return err(pos, "`rw`: no proof arguments to set aside");
            }
            t
        } else {
            target.clone()
        };
        let mut search = search;
        let mut found = self.find_instance(&search, &lhs, pos)?;
        if found.is_none() && !self.st.inherited_acc.is_empty() {
            // Inherited accessors as the parent's (`D.inv x` is
            // `C.inv x`, by definition): the target, then the pattern.
            let s2 = unfold_inherited(self.st, &search);
            let l2 = unfold_inherited(self.st, &self.m.instantiate(&lhs));
            if s2 != search || l2 != lhs {
                if let Some(f) = self.find_instance(&s2, &l2, pos)? {
                    found = Some(f);
                    search = s2;
                }
            }
        }
        if found.is_none() {
            // The target up to β (`(fun x => g x) x` as `g x`, leemath #44).
            let s3 = beta_deep(&search);
            if s3 != search {
                if let Some(f) = self.find_instance(&s3, &lhs, pos)? {
                    found = Some(f);
                    search = s3;
                }
            }
        }
        // The rule's `Decidable` instances (in `ite`, `dite`, `decide`) as
        // holes the target fills: an `if` elaborated under `open Classical`
        // has `propDecidable _`, the rule `Nat.decLt` (leemath #51).
        let (lhs, rhs, heq) = match found {
            None => match self.generalize_decidable(&lhs, &rhs, &heq, pos) {
                Some((l2, r2, h2)) => match self.find_instance(&search, &l2, pos)? {
                    Some(f) => {
                        found = Some(f);
                        (l2, r2, h2)
                    }
                    None => (lhs, rhs, heq),
                },
                None => (lhs, rhs, heq),
            },
            Some(_) => (lhs, rhs, heq),
        };
        let mut lhs = lhs;
        if found.is_none() {
            // The pattern up to beta (`(fun _ => 0) x` as `0`), as the
            // target's metavariables were instantiated.
            let lb = beta_deep(&self.m.instantiate(&lhs));
            if lb != lhs {
                found = self.find_instance(&search, &lb, pos)?;
                lhs = lb;
            }
        }
        if let Some(f) = &found {
            if masks.iter().any(|(x, _)| f.mentions_fvar(Meta::fvar_id(x))) {
                return err(pos, "`rw`: the instance contains a proof");
            }
        }
        if found.is_none() {
            if let Some(res) = self.rewrite_masked(g, r, at, pos, mk0, side0) {
                return res;
            }
        }
        let Some(found) = found else {
            return err(
                pos,
                format!(
                    "`rw`: did not find an instance of the pattern\n  {}",
                    self.pp(&lhs)
                ),
            );
        };
        self.synthesize(false)?;
        // Premises (`h : a ≤ b → f a b = …`) the match did not determine:
        // `simp` proves them, `rw` leaves them as goals.
        let mut side = Vec::new();
        for m in &premises {
            let m = self.m.instantiate(m);
            if !crate::meta::is_flex(&m) {
                continue;
            }
            let mty = self.infer(&m, pos)?;
            let mty = self.m.instantiate(&mty);
            if !merr(pos, self.m.is_prop(&mty))? || self.m.first_unassigned(&mty).is_some() {
                continue;
            }
            let goal = Goal {
                hole: m.clone(),
                ty: mty.clone(),
                live: self.m.live.clone(),
                scope: self.scope.clone(),
            };
            if self.rw_discharge {
                if !self.discharge(&goal, pos) {
                    return err(
                        pos,
                        format!("`simp`: could not prove the premise {}", self.pp(&mty)),
                    );
                }
            } else {
                side.push(goal);
            }
        }
        if iff {
            // `p ↔ q` on the whole of `p`, without `propext`.
            if r.rev || !self.defeq(&found, &target, pos)? {
                return err(
                    pos,
                    "`rw` with `↔` inside a term needs the axiom `propext` (`import Std.Classical`); without it, it rewrites a whole goal or hypothesis",
                );
            }
            let (p, q) = (self.m.instantiate(&lhs), self.m.instantiate(&rhs));
            let heq = self.m.instantiate(&heq);
            if self.m.first_unassigned(&heq).is_some() {
                return err(pos, "`rw`: could not infer every argument of the rule");
            }
            self.rw_side.extend(side);
            return match hyp {
                None => {
                    let ng = self.new_goal(q.clone());
                    let v = self.mk_app_const("Iff.mpr", vec![], vec![p, q, heq, ng.hole.clone()]);
                    self.close(g, &v, pos)?;
                    Ok(Some(ng))
                }
                Some(x) => {
                    let hname = at.unwrap().to_string();
                    let hv =
                        self.mk_app_const("Iff.mp", vec![], vec![p, q.clone(), heq, x.clone()]);
                    let id = Meta::fvar_id(&x);
                    let gty = self.goal_ty(g);
                    if !gty.mentions_fvar(id) {
                        self.m.live.retain(|i| *i != id);
                    }
                    let h2 = self.push_scope_local(&hname, q, None, BinderInfo::Default);
                    let ng = self.new_goal(gty);
                    let lam = self.m.mk_lam(std::slice::from_ref(&h2), ng.hole.clone());
                    self.close(g, &Expr::app(lam, hv), pos)?;
                    Ok(Some(ng))
                }
            };
        }
        // The subterm found, which may differ from the pattern up to defeq.
        let lhs = found;
        let rhs = self.m.instantiate(&rhs);
        // The rule's postponed `by` blocks, now that their goals are known.
        if self.pending_by.len() > pb0 {
            let pend = self.pending_by.split_off(pb0);
            self.run_pending_by(pend)?;
        }
        // An argument known only from the types of others (`β` in
        // `f : α → β`, `g : β → γ`, matched as `fun x => g (f x)`): from
        // the types of the values matched (leemath #50).
        if self.m.first_unassigned(&self.m.instantiate(&heq)).is_some() {
            // `fun x => ?g (?f x)` matched only by postponing.
            if !self.m.postponed.is_empty() && matches!(self.m.first_order_postponed(), Ok(true)) {
                let _ = self.m.process_postponed();
            }
            let (_, hargs) = heq.unfold_apps();
            for a in hargs.iter() {
                if !matches!(a.head().kind(), Kind::MVar(_)) {
                    continue;
                }
                let v = self.m.instantiate(a);
                if crate::meta::is_flex(&v) {
                    continue;
                }
                let Ok(dty) = self.infer(a, pos) else {
                    continue;
                };
                let dty = self.m.instantiate(&dty);
                if self.m.first_unassigned(&dty).is_none() {
                    continue;
                }
                if let Ok(vty) = self.infer(&v, pos) {
                    let vty = self.m.instantiate(&vty);
                    let _ = self.defeq(&dty, &vty, pos);
                }
            }
        }
        let heq = self.m.instantiate(&heq);
        // Every hole left must be a side goal.
        let side_ids: Vec<Expr> = side.iter().map(|g| g.hole.head().clone()).collect();
        if let Some(u) = self.m.first_unassigned(&heq) {
            if !side_ids.contains(&Expr::mvar(u)) {
                let uty = self.m.instantiate(&self.m.mvars[u as usize].ty.clone());
                return err(
                    pos,
                    format!(
                        "`rw`: could not infer every argument of the rule (one of type `{}`)",
                        self.show(&uty)
                    ),
                );
            }
        }
        self.rw_side.extend(side);
        let alpha = self.m.instantiate(&alpha);
        let z = self
            .m
            .push_local("z✝", alpha.clone(), None, BinderInfo::Default);
        let mut body = crate::elab::replace_term_skip_holes(&search, &lhs, &z);
        for (x, p) in masks.iter().rev() {
            body = body.abstract_fvars(&[Meta::fvar_id(x)]).instantiate1(p);
        }
        let motive = self.m.mk_lam(std::slice::from_ref(&z), body.clone());
        let new_target = body.abstract_fvars(&[Meta::fvar_id(&z)]).instantiate1(&rhs);
        let ok = self
            .m
            .type_correct_at(&body, Meta::fvar_id(&z))
            .unwrap_or(false);
        self.m.pop_locals(1 + masks.len());
        if !ok || self.infer(&motive, pos).is_err() {
            if let Some(res) = self.rewrite_masked(g, r, at, pos, mk0, side0) {
                return res;
            }
            return err(
                pos,
                format!(
                    "`rw`: the motive is not type correct: rewriting `{}` here would also change the type of a proof or other argument that depends on it",
                    self.show(&lhs)
                ),
            );
        }
        let tl = merr(pos, self.m.sort_level(&target))?;
        let al = merr(pos, self.m.sort_level(&alpha))?;
        let sort_t = Expr::sort(tl.clone());
        let cong = self.mk_app_const(
            "congrArg",
            vec![al, Level::succ(tl.clone())],
            vec![alpha, sort_t, lhs, rhs, motive, heq],
        );
        match hyp {
            None => {
                let ng = self.new_goal(new_target.clone());
                let v = self.mk_app_const(
                    "Eq.mpr",
                    vec![tl],
                    vec![target, new_target, cong, ng.hole.clone()],
                );
                self.close(g, &v, pos)?;
                Ok(Some(ng))
            }
            Some(x) => {
                let hname = at.unwrap().to_string();
                let hv = self.mk_app_const(
                    "Eq.mp",
                    vec![tl],
                    vec![target, new_target.clone(), cong, x.clone()],
                );
                let id = Meta::fvar_id(&x);
                let gty = self.goal_ty(g);
                if !gty.mentions_fvar(id) {
                    self.m.live.retain(|i| *i != id);
                }
                let h2 = self.push_scope_local(&hname, new_target, None, BinderInfo::Default);
                let ng = self.new_goal(gty);
                let lam = self.m.mk_lam(std::slice::from_ref(&h2), ng.hole.clone());
                self.close(g, &Expr::app(lam, hv), pos)?;
                Ok(Some(ng))
            }
        }
    }

    /// `rewrite` again with the target's proof arguments set aside
    /// (`rw_mask`), after the plain attempt failed; `None` (state restored)
    /// when that fails too, or when already retrying.
    fn rewrite_masked(
        &mut self,
        g: &Goal,
        r: &ast::RwRule,
        at: Option<&str>,
        pos: Pos,
        mk0: crate::meta::Mark,
        side0: usize,
    ) -> Option<EResult<Option<Goal>>> {
        if self.rw_mask {
            return None;
        }
        self.m.rollback(mk0);
        self.rw_side.truncate(side0);
        let live0 = self.m.live.clone();
        self.enter(g);
        self.rw_mask = true;
        let res = self.rewrite(g, r, at, pos);
        self.rw_mask = false;
        match res {
            Ok(x) => Some(Ok(x)),
            Err(_) => {
                self.m.live = live0;
                self.m.rollback(mk0);
                self.rw_side.truncate(side0);
                None
            }
        }
    }

    /// `e` with each closed proof argument replaced by a new local `p✝` of
    /// its type; `out` gets the (local, proof) pairs, in order.
    fn mask_proofs(&mut self, e: &Expr, out: &mut Vec<(Expr, Expr)>) -> Expr {
        match e.kind() {
            Kind::App(..) => {
                let (f, args) = e.unfold_apps();
                let f2 = self.mask_proofs(&f, out);
                let mut new_args = Vec::with_capacity(args.len());
                for a in args.iter() {
                    if a.is_closed()
                        && !a.has_mvar()
                        && matches!(a.kind(), Kind::App(..) | Kind::Lam(..) | Kind::Proj(..))
                    {
                        if let Ok(ty) = self.m.infer(a) {
                            if let Ok(true) = self.m.is_prop(&ty) {
                                let ty = self.m.instantiate(&ty);
                                let x = self.m.push_local("p✝", ty, None, BinderInfo::Default);
                                out.push((x.clone(), a.clone()));
                                new_args.push(x);
                                continue;
                            }
                        }
                    }
                    new_args.push(self.mask_proofs(a, out));
                }
                Expr::apps(f2, new_args)
            }
            Kind::Lam(b, t, body) => Expr::lam(
                b.clone(),
                self.mask_proofs(t, out),
                self.mask_proofs(body, out),
            ),
            Kind::Pi(b, t, body) => Expr::pi(
                b.clone(),
                self.mask_proofs(t, out),
                self.mask_proofs(body, out),
            ),
            _ => e.clone(),
        }
    }

    /// `unfold f`: replaces `f` by its value; the declaration unfolds `f`.
    fn unfold_in(&mut self, g: &Goal, n: &str, at: Option<&str>, pos: Pos) -> EResult<Goal> {
        let Some(full) = self.st.resolve_global(n) else {
            return err(pos, format!("unknown definition `{n}`"));
        };
        let Some(d) = self.st.env.get(&full).cloned() else {
            return err(pos, format!("unknown definition `{n}`"));
        };
        let DeclKind::Def {
            value,
            transparency,
            ..
        } = &d.kind
        else {
            return err(pos, format!("`{full}` is not a definition"));
        };
        if *transparency == lee_core::env::Transparency::Sealed {
            return err(pos, sealed_msg(&full));
        }
        if !self.m.unfold.contains(&full) {
            self.m.unfold.push(full.clone());
        }
        self.st.tac_unfold.borrow_mut().push(full.clone());
        let unfold = |e: &Expr| delta(e, &full, &d.lparams, value);
        match at {
            None => {
                let gty = self.goal_ty(g);
                let t = unfold(&gty);
                let ng = self.new_goal(t);
                self.close(g, &ng.hole.clone(), pos)?;
                Ok(ng)
            }
            Some(h) => {
                let Some(x) = self.lookup_hyp(h) else {
                    return err(pos, format!("unknown hypothesis `{h}`"));
                };
                let ty = self
                    .m
                    .instantiate(&self.m.locals[&Meta::fvar_id(&x)].ty.clone());
                let t = unfold(&ty);
                let h2 = self.push_scope_local(h, t, None, BinderInfo::Default);
                let gty = self.goal_ty(g);
                let ng = self.new_goal(gty);
                let lam = self.m.mk_lam(std::slice::from_ref(&h2), ng.hole.clone());
                self.close(g, &Expr::app(lam, x), pos)?;
                Ok(ng)
            }
        }
    }

    fn tac_calc(
        &mut self,
        g: &Goal,
        steps: &[(ast::Expr, ast::Expr)],
        pos: Pos,
    ) -> EResult<Vec<Goal>> {
        let mut acc: Option<(Expr, Expr, Expr, Expr, Vec<Level>)> = None; // (α, a, b, proof, levels)
        for (rel, prf) in steps {
            let t = self.elab_type(rel)?;
            let t = self.m.instantiate(&t);
            let (h, args) = t.unfold_apps();
            if h.const_name().map(|n| &**n) != Some("Eq") || args.len() != 3 {
                return err(rel.pos, "`calc` supports `=` steps");
            }
            let Kind::Const(_, ls) = h.kind() else {
                unreachable!()
            };
            if let Some((_, _, b, _, _)) = &acc {
                if !self.defeq(&args[1], b, rel.pos)? {
                    return err(
                        rel.pos,
                        "`calc`: this step does not start where the last ended",
                    );
                }
            }
            let p = self.check(prf, &t)?;
            self.synthesize(false)?;
            let args: Vec<Expr> = args.iter().map(|a| self.m.instantiate(a)).collect();
            acc = Some(match acc {
                None => (
                    args[0].clone(),
                    args[1].clone(),
                    args[2].clone(),
                    p,
                    ls.to_vec(),
                ),
                Some((al, a, b, q, ls0)) => {
                    let tr = Expr::apps(
                        Expr::cnst("Eq.trans".into(), ls0.clone()),
                        [al.clone(), a.clone(), b, args[2].clone(), q, p],
                    );
                    (al, a, args[2].clone(), tr, ls0)
                }
            });
        }
        let Some((al, a, b, p, ls)) = acc else {
            return err(pos, "empty `calc`");
        };
        let t = Expr::apps(Expr::cnst("Eq".into(), ls), [al, a, b]);
        let gty = self.goal_ty(g);
        if !self.defeq(&t, &gty, pos)? {
            return err(
                pos,
                format!("`calc` proves `{}`, not the goal", self.show(&t)),
            );
        }
        self.close(g, &p, pos)?;
        Ok(vec![])
    }
}

pub fn mentions_mvar(e: &Expr, id: u64) -> bool {
    if !e.has_mvar() {
        return false;
    }
    match e.kind() {
        Kind::MVar(i) => *i == id,
        Kind::App(f, a) => mentions_mvar(f, id) || mentions_mvar(a, id),
        Kind::Lam(_, d, b) | Kind::Pi(_, d, b) => mentions_mvar(d, id) || mentions_mvar(b, id),
        Kind::Let(_, t, v, b) => {
            mentions_mvar(t, id) || mentions_mvar(v, id) || mentions_mvar(b, id)
        }
        Kind::Proj(_, _, x) => mentions_mvar(x, id),
        _ => false,
    }
}

/// `(fun x => b) a ...` at the head, reduced.
/// Raises the loose bound variables `≥ k` of `e` by `n`.
fn lift_bvars(e: &Expr, n: u32, k: u32) -> Expr {
    if n == 0 || e.bvar_range() <= k {
        return e.clone();
    }
    match e.kind() {
        Kind::BVar(i) if *i >= k => Expr::bvar(i + n),
        Kind::App(f, a) => Expr::app(lift_bvars(f, n, k), lift_bvars(a, n, k)),
        Kind::Lam(b, d, body) => {
            Expr::lam(b.clone(), lift_bvars(d, n, k), lift_bvars(body, n, k + 1))
        }
        Kind::Pi(b, d, body) => {
            Expr::pi(b.clone(), lift_bvars(d, n, k), lift_bvars(body, n, k + 1))
        }
        Kind::Let(x, t, v, body) => Expr::let_(
            x.clone(),
            lift_bvars(t, n, k),
            lift_bvars(v, n, k),
            lift_bvars(body, n, k + 1),
        ),
        Kind::Proj(sn, i, x) => Expr::proj(sn.clone(), *i, lift_bvars(x, n, k)),
        _ => e.clone(),
    }
}

/// `body[0 := v]` where `v` may have loose bound variables.
fn subst_open(body: &Expr, v: &Expr, k: u32) -> Expr {
    if body.bvar_range() <= k {
        return body.clone();
    }
    match body.kind() {
        Kind::BVar(i) if *i == k => lift_bvars(v, k, 0),
        Kind::BVar(i) if *i > k => Expr::bvar(i - 1),
        Kind::App(f, a) => Expr::app(subst_open(f, v, k), subst_open(a, v, k)),
        Kind::Lam(b, d, bd) => Expr::lam(b.clone(), subst_open(d, v, k), subst_open(bd, v, k + 1)),
        Kind::Pi(b, d, bd) => Expr::pi(b.clone(), subst_open(d, v, k), subst_open(bd, v, k + 1)),
        Kind::Let(x, t, val, bd) => Expr::let_(
            x.clone(),
            subst_open(t, v, k),
            subst_open(val, v, k),
            subst_open(bd, v, k + 1),
        ),
        Kind::Proj(sn, i, x) => Expr::proj(sn.clone(), *i, subst_open(x, v, k)),
        _ => body.clone(),
    }
}

/// Every beta redex reduced, under binders too.
pub fn beta_deep(e: &Expr) -> Expr {
    match e.kind() {
        Kind::App(f, a) => {
            let f = beta_deep(f);
            let a = beta_deep(a);
            if let Kind::Lam(_, _, body) = f.kind() {
                return beta_deep(&subst_open(body, &a, 0));
            }
            Expr::app(f, a)
        }
        Kind::Lam(b, d, body) => Expr::lam(b.clone(), beta_deep(d), beta_deep(body)),
        Kind::Pi(b, d, body) => Expr::pi(b.clone(), beta_deep(d), beta_deep(body)),
        _ => e.clone(),
    }
}

pub fn head_beta(e: &Expr) -> Expr {
    let (h, args) = e.unfold_apps();
    if args.is_empty() || !matches!(h.kind(), Kind::Lam(..)) {
        return e.clone();
    }
    let r = crate::meta::beta(&h, &args);
    if r == *e {
        return r;
    }
    head_beta(&r)
}

/// `Nat.zero` as `0` and `Nat.succ n` as `n + 1`.
pub fn nat_pretty(e: &Expr) -> Expr {
    let (h, args) = e.unfold_apps();
    if let Some(n) = h.const_name() {
        if &**n == "Nat.zero" && args.is_empty() {
            return Expr::nat(lee_core::bignum::BigNat::from_u64(0));
        }
        if &**n == "Nat.succ" && args.len() == 1 {
            let a = nat_pretty(&args[0]);
            if let Kind::Nat(k) = a.kind() {
                return Expr::nat(k.add(&lee_core::bignum::BigNat::from_u64(1)));
            }
            return Expr::apps(
                Expr::cnst("Add.add".into(), vec![Level::Zero]),
                [
                    Expr::cnst("Nat".into(), vec![]),
                    Expr::cnst("instAddNat".into(), vec![]),
                    a,
                    Expr::nat(lee_core::bignum::BigNat::from_u64(1)),
                ],
            );
        }
    }
    match e.kind() {
        Kind::App(f, a) => Expr::app(nat_pretty(f), nat_pretty(a)),
        Kind::Pi(b, d, body) => Expr::pi(b.clone(), nat_pretty(d), nat_pretty(body)),
        Kind::Lam(b, d, body) => Expr::lam(b.clone(), nat_pretty(d), nat_pretty(body)),
        _ => e.clone(),
    }
}

/// Replaces the constant `n` by its value, reducing the applications.
/// Why an opaque constant does not unfold.
pub(crate) fn sealed_msg(n: &Name) -> String {
    format!("`{n}` is a `partial def` or `opaque`: it never unfolds (its value in proofs is not what runs)")
}

fn delta(e: &Expr, n: &Name, lparams: &[Name], value: &Expr) -> Expr {
    let (h, args) = e.unfold_apps();
    if let Kind::Const(c, ls) = h.kind() {
        if c == n {
            let v = value.instantiate_levels(lparams, ls);
            let args: Vec<Expr> = args.iter().map(|a| delta(a, n, lparams, value)).collect();
            // Beta only with closed arguments (see `instantiate`).
            if !args.iter().all(Expr::is_closed) {
                return Expr::apps(v, args);
            }
            return head_beta(&Expr::apps(v, args));
        }
    }
    match e.kind() {
        Kind::App(f, a) => Expr::app(delta(f, n, lparams, value), delta(a, n, lparams, value)),
        Kind::Pi(b, d, body) => Expr::pi(
            b.clone(),
            delta(d, n, lparams, value),
            delta(body, n, lparams, value),
        ),
        Kind::Lam(b, d, body) => Expr::lam(
            b.clone(),
            delta(d, n, lparams, value),
            delta(body, n, lparams, value),
        ),
        _ => e.clone(),
    }
}

/// An rcases pattern as a match pattern; nested alternatives get a fresh
/// name and are split afterwards.
fn lower_rpat(p: &RPat, later: &mut Vec<(String, RPat)>, counter: &mut usize, pos: Pos) -> Pattern {
    match p {
        RPat::Name(n) if n == "_" => Pattern::Wild(pos),
        RPat::Name(n) => Pattern::Var(n.clone(), pos),
        RPat::Tuple(items) => Pattern::Anon(
            items
                .iter()
                .map(|i| lower_rpat(i, later, counter, pos))
                .collect(),
            pos,
        ),
        RPat::Alts(_) => {
            // Unique across `rcases` calls: an earlier call's hidden
            // hypothesis stays in scope, and must not be taken for this one's
            // (leemath #25).
            static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let k = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let n = format!("rcases✝{k}");
            *counter += 1;
            later.push((n.clone(), p.clone()));
            Pattern::Var(n, pos)
        }
    }
}

impl<'a> Elab<'a> {
    /// `simp`: rewrite with the rules and the `@[simp]` lemmas until none
    /// applies, then close the goal with `rfl`, `True.intro` or `decide`.
    fn tac_simp(
        &mut self,
        g: &Goal,
        only: bool,
        rules: &[ast::RwRule],
        at: Option<&str>,
        pos: Pos,
    ) -> EResult<Vec<Goal>> {
        // `simp [f]` for a `def` given by arms: its equations, not its
        // unfolded value (whose recursive calls are no longer `f x`).
        let mut all: Vec<ast::RwRule> = Vec::new();
        let mut eq_defs: Vec<Name> = Vec::new();
        for r in rules {
            if let (false, ast::ExprKind::Ident(n, None)) = (r.rev, &r.e.kind) {
                if self.lookup_local(n).is_none() {
                    if let Some(full) = self.st.resolve_global(n) {
                        if let Some(eqs) = self.def_equations(&full, pos) {
                            if !self.m.unfold.contains(&full) {
                                self.m.unfold.push(full.clone());
                            }
                            self.st.tac_unfold.borrow_mut().push(full.clone());
                            eq_defs.push(full.clone());
                            all.extend(eqs.into_iter().map(|e| ast::RwRule { rev: false, e }));
                            continue;
                        }
                    }
                }
            }
            all.push(r.clone());
        }
        // Zeta first, as Lean's `simp` does: `let x := v; b` is `b[v/x]`
        // (the goal changes to a definitionally equal one).
        self.enter(g);
        let zg;
        let mut pre_changed = false;
        let g = if at.is_none() {
            let t = self.m.instantiate(&self.goal_ty(g));
            let t2 = self.iota_all(&zeta_all(&t), pos)?;
            if t2 != t {
                zg = self.new_goal(t2);
                self.close(g, &zg.hole.clone(), pos)?;
                pre_changed = true;
                &zg
            } else {
                g
            }
        } else {
            g
        };
        // An `if` whose condition a given hypothesis (or `rfl`) decides:
        // `if_pos h`/`if_neg h` first, before the condition is rewritten
        // to `True` under an instance that still decides the old one.
        self.enter(g);
        let has_ite = {
            let t = self.target_of(g, at);
            self.m.instantiate(&t).mentions_const(&"ite".into())
        };
        if has_ite && self.st.resolve_global("ite_of_pos").is_some() {
            let mut pre: Vec<ast::RwRule> = Vec::new();
            let app = |f: &str, a: ast::Expr| ast::Expr {
                pos,
                kind: ast::ExprKind::App(Box::new(ident(f, pos)), vec![ast::Arg::Pos(a)]),
            };
            for r in rules {
                // Not a definition to unfold: a proof, perhaps of a condition.
                let is_def = match &r.e.kind {
                    ast::ExprKind::Ident(n, None) => {
                        self.lookup_local(n).is_none()
                            && self.st.resolve_global(n).is_some_and(|f| {
                                matches!(
                                    self.st.env.get(&f).map(|d| &d.kind),
                                    Some(DeclKind::Def { .. })
                                )
                            })
                    }
                    _ => false,
                };
                if !r.rev && !is_def {
                    for f in ["ite_of_pos", "ite_of_neg"] {
                        pre.push(ast::RwRule {
                            rev: false,
                            e: app(f, r.e.clone()),
                        });
                    }
                }
            }
            pre.push(ast::RwRule {
                rev: false,
                e: app("ite_of_pos", ident("rfl", pos)),
            });
            // Conditions `simp` decides by itself, as Lean's simprocs do:
            // `n < n` is false, `n ≤ n` and `n < n + 1` are true.
            if !only {
                let hole = || ast::Expr {
                    pos,
                    kind: ast::ExprKind::Hole,
                };
                for (f, lemma) in [
                    ("ite_of_neg", "Nat.lt_irrefl"),
                    ("ite_of_pos", "Nat.le_refl"),
                    ("ite_of_pos", "Nat.lt_succ_self"),
                ] {
                    if self.st.resolve_global(lemma).is_some() {
                        pre.push(ast::RwRule {
                            rev: false,
                            e: app(f, app(lemma, hole())),
                        });
                    }
                }
            }
            pre.append(&mut all);
            all = pre;
        }
        if !only {
            let lemmas = self.st.simp_lemmas.clone();
            for n in lemmas {
                all.push(ast::RwRule {
                    rev: false,
                    e: ident(&n, pos),
                });
            }
        }
        let saved = std::mem::replace(&mut self.rw_discharge, true);
        let n0 = self.eq_defs.len();
        let ns0 = self.st.eq_ns.borrow().len();
        for d in &eq_defs {
            if let Some(i) = d.rfind('.') {
                self.st.eq_ns.borrow_mut().push(d[..i].to_string());
            }
        }
        self.eq_defs.extend(eq_defs);
        let r = self.simp_loop(g, &all, at, pos);
        self.eq_defs.truncate(n0);
        self.st.eq_ns.borrow_mut().truncate(ns0);
        self.rw_discharge = saved;
        let goals = match r {
            // The zeta/iota pass alone changed the goal.
            Err(e) if pre_changed && e.msg.contains("made no progress") => vec![g.clone()],
            r => r?,
        };
        if at.is_some() {
            return Ok(goals);
        }
        // Rules may expose new redexes (`cond true a b` unfolds to a
        // `Bool.casesOn` on `true`): reduce them too.
        let mut out = Vec::with_capacity(goals.len());
        for ng in goals {
            self.enter(&ng);
            let t = self.m.instantiate(&self.goal_ty(&ng));
            let t2 = self.iota_all(&t, pos)?;
            if t2 != t {
                let g2 = self.new_goal(t2);
                self.close(&ng, &g2.hole.clone(), pos)?;
                out.push(g2);
            } else {
                out.push(ng);
            }
        }
        Ok(out)
    }

    /// Replaces `S.f (S.mk xs)` by the field's value in the goal (or
    /// hypothesis `at`); `None` if there is none.
    fn dsimp_proj(&mut self, g: &Goal, at: Option<&str>, pos: Pos) -> EResult<Option<Goal>> {
        let t = self.target_of(g, at);
        let t = self.m.instantiate(&t);
        let t2 = self.proj_ctor(&t);
        if t2 == t {
            return Ok(None);
        }
        match at {
            None => {
                let ng = self.new_goal(t2);
                self.close(g, &ng.hole.clone(), pos)?;
                Ok(Some(ng))
            }
            Some(h) => {
                let Some(x) = self.lookup_local(h) else {
                    return Ok(None);
                };
                let h2 = self.push_scope_local(h, t2, None, BinderInfo::Default);
                let gty = self.goal_ty(g);
                let ng = self.new_goal(gty);
                let lam = self.m.mk_lam(std::slice::from_ref(&h2), ng.hole.clone());
                self.close(g, &Expr::app(lam, x), pos)?;
                Ok(Some(ng))
            }
        }
    }

    fn proj_ctor(&self, e: &Expr) -> Expr {
        match e.kind() {
            Kind::App(..) => {
                let (h, args) = e.unfold_apps();
                let args: Vec<Expr> = args.iter().map(|a| self.proj_ctor(a)).collect();
                if let Some(f) = h.const_name() {
                    let fs = f.to_string();
                    if let Some((sname, field)) = fs.rsplit_once('.') {
                        if let Some(si) = self.st.structs.get(&Name::from(sname)) {
                            let i = si.fields.iter().position(|x| x.to_string() == field);
                            if let Some(i) = i {
                                if args.len() > si.nparams {
                                    let (ch, cargs) = args[si.nparams].unfold_apps();
                                    if ch.const_name() == Some(&si.ctor)
                                        && cargs.len() == si.nparams + si.fields.len()
                                    {
                                        let v = cargs[si.nparams + i].clone();
                                        let rest = args[si.nparams + 1..].to_vec();
                                        let closed = rest.iter().all(Expr::is_closed);
                                        let r = Expr::apps(v, rest);
                                        return if closed {
                                            self.proj_ctor(&head_beta(&r))
                                        } else {
                                            r
                                        };
                                    }
                                }
                            }
                        }
                    }
                }
                let h = self.proj_ctor(&h);
                // Beta only with closed arguments: `instantiate` does not
                // lift loose bound variables.
                if matches!(h.kind(), Kind::Lam(..)) && args.iter().all(Expr::is_closed) {
                    // Beta, and whatever that exposes.
                    return self.proj_ctor(&head_beta(&Expr::apps(h, args)));
                }
                Expr::apps(h, args)
            }
            Kind::Lam(b, d, body) => Expr::lam(b.clone(), self.proj_ctor(d), self.proj_ctor(body)),
            Kind::Pi(b, d, body) => Expr::pi(b.clone(), self.proj_ctor(d), self.proj_ctor(body)),
            _ => e.clone(),
        }
    }

    /// The equations of a `def` given by arms, as terms
    /// `(fun xs => rfl : ∀ xs, f xs pats = rhs)`: an arm that only applies
    /// after the earlier ones fail is not `rfl`, and its rule fails.
    fn def_equations(&self, full: &Name, pos: Pos) -> Option<Vec<ast::Expr>> {
        let (binders, arms) = self.st.def_arms.get(full)?.clone();
        let mk = |kind| ast::Expr { pos, kind };
        // Overlapping arms (`[x]` before `_ :: xs`): as in Lean, a later arm
        // is split where an earlier one has a constructor, so that each
        // equation holds; the cases an earlier arm takes fail `rfl` and drop.
        let mut cases: Vec<(Vec<Pattern>, &ast::Arm)> = Vec::new();
        for (i, arm) in arms.iter().enumerate() {
            let earlier: Vec<&Vec<Pattern>> = arms[..i].iter().map(|a| &a.pats).collect();
            let mut todo = vec![(arm.pats.clone(), 0u32)];
            let mut done = Vec::new();
            while let Some((ps, d)) = todo.pop() {
                let split = if d < 3 && done.len() + todo.len() < 16 {
                    self.pat_split(&ps, &earlier)
                } else {
                    None
                };
                match split {
                    Some(more) => todo.extend(more.into_iter().rev().map(|q| (q, d + 1))),
                    None => done.push(ps),
                }
            }
            if done.len() > 1 {
                // The unsplit equation too, in case it holds.
                cases.push((arm.pats.clone(), arm));
            }
            cases.extend(done.into_iter().map(|ps| (ps, arm)));
        }
        let mut out = Vec::new();
        'arms: for (pats, arm) in &cases {
            self.as_lets.borrow_mut().clear();
            let mut vars: Vec<String> = Vec::new();
            let mut args = Vec::new();
            for p in pats {
                match self.pat_expr(p, &mut vars, pos) {
                    Some(e) => args.push(e),
                    None => continue 'arms,
                }
            }
            let mut fargs: Vec<ast::Arg> = binders
                .iter()
                .filter(|b| b.kind == ast::BinderKind::Explicit)
                .map(|b| ast::Arg::Pos(mk(ast::ExprKind::Ident(b.name.clone(), None))))
                .collect();
            fargs.extend(args.into_iter().map(ast::Arg::Pos));
            let head = mk(ast::ExprKind::Ident(format!("_root_.{full}"), None));
            let lhs = if fargs.is_empty() {
                head
            } else {
                mk(ast::ExprKind::App(Box::new(head), fargs))
            };
            let mut eq = mk(ast::ExprKind::BinOp(
                "=",
                Box::new(lhs),
                Box::new(arm.rhs.clone()),
            ));
            for (x, e) in self.as_lets.borrow_mut().drain(..).rev() {
                eq = mk(ast::ExprKind::Let(
                    x,
                    vec![],
                    None,
                    Box::new(e),
                    Box::new(eq),
                ));
            }
            // `{α : Type u}`: the use site has no `u` of its own (and a
            // different universe), so the type is left to inference.
            let mut bs: Vec<ast::Binder> = binders
                .iter()
                .map(|b| {
                    let sort = matches!(
                        b.ty.as_ref().map(|t| &t.kind),
                        Some(ast::ExprKind::Sort(_) | ast::ExprKind::Type(_))
                    );
                    if sort && b.kind != ast::BinderKind::Explicit {
                        ast::Binder {
                            ty: None,
                            ..b.clone()
                        }
                    } else {
                        b.clone()
                    }
                })
                .collect();
            for v in &vars {
                bs.push(ast::Binder {
                    name: v.clone(),
                    ty: None,
                    kind: ast::BinderKind::Explicit,
                    mult: ast::Mult::Many,
                    pos,
                });
            }
            let rfl = mk(ast::ExprKind::Ident("rfl".into(), None));
            let (ty, proof) = if bs.is_empty() {
                (eq, rfl)
            } else {
                let lam_bs = bs
                    .iter()
                    .map(|b| ast::Binder {
                        ty: None,
                        ..b.clone()
                    })
                    .collect();
                (
                    mk(ast::ExprKind::Pi(bs, Box::new(eq))),
                    mk(ast::ExprKind::Lam(lam_bs, Box::new(rfl))),
                )
            };
            out.push(mk(ast::ExprKind::Ascribe(Box::new(proof), Box::new(ty))));
        }
        Some(out)
    }

    /// The constructor a pattern starts with, by full name.
    fn pat_ctor(&self, p: &Pattern) -> Option<Name> {
        let n = match p {
            Pattern::Ctor(c, _, _) => c,
            Pattern::Var(n, _) => n,
            _ => return None,
        };
        let f = self.st.resolve_global(n)?;
        matches!(
            self.st.env.get(&f).map(|d| &d.kind),
            Some(DeclKind::Ctor { .. })
        )
        .then_some(f)
    }

    /// `ps` with its first variable (or `_`) that some earlier arm matches
    /// with a constructor replaced by each constructor of that type.
    fn pat_split(&self, ps: &[Pattern], earlier: &[&Vec<Pattern>]) -> Option<Vec<Vec<Pattern>>> {
        // Paths: an argument index, then constructor-argument indices.
        fn at<'a>(ps: &'a [Pattern], path: &[usize]) -> Option<&'a Pattern> {
            let (&i, more) = path.split_first()?;
            let p = ps.get(i)?;
            if more.is_empty() {
                return Some(p);
            }
            match p {
                Pattern::Ctor(_, qs, _) => at(qs, more),
                Pattern::As(_, q, _) => match &**q {
                    Pattern::Ctor(_, qs, _) => at(qs, more),
                    _ => None,
                },
                _ => None,
            }
        }
        fn set(ps: &mut [Pattern], path: &[usize], new: Pattern) {
            let (&i, more) = path.split_first().unwrap();
            if more.is_empty() {
                ps[i] = new;
                return;
            }
            match &mut ps[i] {
                Pattern::Ctor(_, qs, _) => set(qs, more, new),
                Pattern::As(_, q, _) => {
                    if let Pattern::Ctor(_, qs, _) = &mut **q {
                        set(qs, more, new)
                    }
                }
                _ => {}
            }
        }
        fn vars(ps: &[Pattern], path: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
            for (i, p) in ps.iter().enumerate() {
                path.push(i);
                match p {
                    Pattern::Var(..) | Pattern::Wild(_) => out.push(path.clone()),
                    Pattern::Ctor(_, qs, _) => vars(qs, path, out),
                    Pattern::As(_, q, _) => {
                        if let Pattern::Ctor(_, qs, _) = &**q {
                            vars(qs, path, out)
                        }
                    }
                    _ => {}
                }
                path.pop();
            }
        }
        let mut paths = Vec::new();
        vars(ps, &mut Vec::new(), &mut paths);
        for path in paths {
            let p = at(ps, &path)?;
            if self.pat_ctor(p).is_some() {
                continue;
            }
            let Some(c) = earlier
                .iter()
                .filter_map(|e| at(e, &path))
                .find_map(|q| self.pat_ctor(q))
            else {
                continue;
            };
            let Some(DeclKind::Ctor { induct, .. }) = self.st.env.get(&c).map(|d| &d.kind) else {
                continue;
            };
            let Some(DeclKind::Inductive { ctors, .. }) = self.st.env.get(induct).map(|d| &d.kind)
            else {
                continue;
            };
            let pos = p.pos();
            let mut out = Vec::new();
            for k in ctors {
                let Some(DeclKind::Ctor { nfields, .. }) = self.st.env.get(k).map(|d| &d.kind)
                else {
                    return None;
                };
                let mut q = ps.to_vec();
                let args = (0..*nfields).map(|_| Pattern::Wild(pos)).collect();
                let c = Pattern::Ctor(k.to_string(), args, pos);
                let c = match p {
                    Pattern::Var(x, _) => Pattern::As(x.clone(), Box::new(c), pos),
                    _ => c,
                };
                set(&mut q, &path, c);
                out.push(q);
            }
            return Some(out);
        }
        None
    }

    /// A pattern as a term; its variables are added to `vars`.
    fn pat_expr(&self, p: &Pattern, vars: &mut Vec<String>, pos: Pos) -> Option<ast::Expr> {
        let mk = |kind| ast::Expr { pos, kind };
        let ctor = |n: &str| -> ast::Expr {
            match n.strip_prefix('.') {
                Some(d) => mk(ast::ExprKind::DotIdent(d.to_string())),
                None => mk(ast::ExprKind::Ident(n.to_string(), None)),
            }
        };
        Some(match p {
            Pattern::Var(n, _) => {
                let is_ctor = n.starts_with('.')
                    || self.st.resolve_global(n).is_some_and(|f| {
                        matches!(
                            self.st.env.get(&f).map(|d| &d.kind),
                            Some(DeclKind::Ctor { .. })
                        )
                    });
                if is_ctor {
                    ctor(n)
                } else {
                    vars.push(n.clone());
                    mk(ast::ExprKind::Ident(n.clone(), None))
                }
            }
            Pattern::Wild(_) => {
                let n = format!("_w{}", vars.len());
                vars.push(n.clone());
                mk(ast::ExprKind::Ident(n, None))
            }
            Pattern::Ctor(c, ps, _) => {
                let mut args = Vec::new();
                for q in ps {
                    args.push(ast::Arg::Pos(self.pat_expr(q, vars, pos)?));
                }
                if args.is_empty() {
                    ctor(c)
                } else {
                    mk(ast::ExprKind::App(Box::new(ctor(c)), args))
                }
            }
            Pattern::Num(n, _) => mk(ast::ExprKind::Num(n.clone())),
            Pattern::Add(q, k, _) => {
                let q = self.pat_expr(q, vars, pos)?;
                mk(ast::ExprKind::BinOp(
                    "+",
                    Box::new(q),
                    Box::new(mk(ast::ExprKind::Num(k.clone()))),
                ))
            }
            Pattern::Str(t, _) => mk(ast::ExprKind::Str(t.clone())),
            Pattern::Char(c, _) => mk(ast::ExprKind::Char(*c)),
            Pattern::Anon(ps, _) => {
                let mut es = Vec::new();
                for q in ps {
                    es.push(self.pat_expr(q, vars, pos)?);
                }
                mk(ast::ExprKind::Anon(es))
            }
            Pattern::Inaccessible(e) => (**e).clone(),
            // `x@p`: `x` is bound by a `let` around the equation (recorded
            // as `@x` followed by its value's variables).
            Pattern::As(x, q, _) => {
                let e = self.pat_expr(q, vars, pos)?;
                self.as_lets.borrow_mut().push((x.clone(), e.clone()));
                e
            }
        })
    }

    /// Proves a side condition with `assumption`, `rfl`, `decide` or `omega`.
    fn discharge(&mut self, goal: &Goal, pos: Pos) -> bool {
        let saved = (self.m.live.clone(), self.scope.clone());
        let t = |kind| Tactic { kind, pos };
        let tac = t(TacticKind::First(vec![
            vec![t(TacticKind::Assumption)],
            vec![t(TacticKind::Rfl)],
            vec![t(TacticKind::Decide)],
            vec![t(TacticKind::Omega)],
        ]));
        let mk = self.m.mark();
        let inner = std::mem::replace(&mut self.rw_discharge, false);
        let mut goals = vec![goal.clone()];
        let ok = matches!(
            self.run_tacs(std::slice::from_ref(&tac), &mut goals),
            Ok(())
        ) && goals.is_empty();
        self.rw_discharge = inner;
        if !ok {
            self.m.rollback(mk);
        }
        self.m.live = saved.0;
        self.scope = saved.1;
        ok
    }

    fn simp_loop(
        &mut self,
        g: &Goal,
        all: &[ast::RwRule],
        at: Option<&str>,
        pos: Pos,
    ) -> EResult<Vec<Goal>> {
        if at.is_none() {
            self.enter(g);
            let mk = self.m.mark();
            if self.mem_closer(g, pos).is_ok() {
                return Ok(vec![]);
            }
            self.m.rollback(mk);
        }
        let mut cur = g.clone();
        let mut progress = false;
        let mut rounds = 0;
        loop {
            let mut changed = false;
            // `(S.mk a b).f` is the field's value (Lean's `dsimp`).
            self.enter(&cur);
            if let Some(n) = self.dsimp_proj(&cur, at, pos)? {
                cur = n;
                changed = true;
                progress = true;
            }
            for r in all {
                if rounds > 200 {
                    break;
                }
                self.enter(&cur);
                let mk = self.m.mark();
                let before = self.target_of(&cur, at);
                match self.rewrite(&cur, r, at, pos) {
                    Ok(Some(n)) => {
                        let after = self.target_of(&n, at);
                        if after == before {
                            self.m.rollback(mk);
                            continue;
                        }
                        cur = n;
                        changed = true;
                        progress = true;
                        rounds += 1;
                        // Project out structure literals an unfolding made,
                        // before a rule rewrites inside their proof fields.
                        self.enter(&cur);
                        if let Some(n) = self.dsimp_proj(&cur, at, pos)? {
                            cur = n;
                        }
                    }
                    Ok(None) => return Ok(vec![]),
                    Err(e) => {
                        if std::env::var_os("LEE_DEBUG_SIMP").is_some() {
                            eprintln!("simp: rule failed: {}", e.msg);
                        }
                        self.m.rollback(mk)
                    }
                }
            }
            if !changed || rounds > 200 {
                break;
            }
        }
        self.enter(&cur);
        match at {
            None => {
                for k in 0..4 {
                    let mk = self.m.mark();
                    let r = match k {
                        3 => self.mem_closer(&cur, pos),
                        0 => self.tac_rfl(&cur, pos),
                        1 => {
                            let ty = self.goal_ty(&cur);
                            let w = self.whnf(&ty, pos)?;
                            if w.const_name().map(|n| &**n) == Some("True") {
                                self.close(&cur, &Expr::cnst("True.intro".into(), vec![]), pos)
                            } else {
                                err(pos, "")
                            }
                        }
                        _ => {
                            let ty = self.goal_ty(&cur);
                            if ty.has_fvar() || self.m.first_unassigned(&ty).is_some() {
                                err(pos, "")
                            } else {
                                self.tac_decide(&cur, pos)
                            }
                        }
                    };
                    if r.is_ok() {
                        return Ok(vec![]);
                    }
                    self.m.rollback(mk);
                }
            }
            Some(_) => {
                let mk = self.m.mark();
                if self.tac_contradiction(&cur, pos).is_ok() {
                    return Ok(vec![]);
                }
                self.m.rollback(mk);
            }
        }
        if !progress {
            return err(pos, "`simp` made no progress");
        }
        Ok(vec![cur])
    }

    /// `generalize h : e = x at hs`.
    fn tac_generalize(
        &mut self,
        g: &Goal,
        h: Option<&str>,
        e: &ast::Expr,
        x: &str,
        at: &[String],
        pos: Pos,
    ) -> EResult<Vec<Goal>> {
        let mut cur = g.clone();
        for n in at.iter().rev() {
            self.enter(&cur);
            cur = self.revert1(&cur, n, pos)?;
        }
        self.enter(&cur);
        let (ev, ety) = self.elab(e, None)?;
        self.synthesize(false)?;
        let ev = self.m.instantiate(&ev);
        let ety = self.m.instantiate(&ety);
        let lvl = merr(pos, self.m.sort_level(&ety))?;
        let gty = self.goal_ty(&cur);
        let z = self.m.push_local(x, ety.clone(), None, BinderInfo::Default);
        let body = crate::elab::replace_term(&gty, &ev, &z);
        let t = if h.is_some() {
            let eq = self.mk_app_const(
                "Eq",
                vec![lvl.clone()],
                vec![ety.clone(), ev.clone(), z.clone()],
            );
            let hh = self.m.push_local("h", eq, None, BinderInfo::Default);
            let t = self.m.mk_pi(&[z.clone(), hh], body);
            self.m.pop_locals(2);
            t
        } else {
            let t = self.m.mk_pi(std::slice::from_ref(&z), body);
            self.m.pop_locals(1);
            t
        };
        if self.infer(&t, pos).is_err() {
            return err(pos, "`generalize`: the result is not type correct");
        }
        let ng = self.new_goal(t);
        let mut v = Expr::app(ng.hole.clone(), ev.clone());
        if h.is_some() {
            let refl = self.mk_app_const("Eq.refl", vec![lvl], vec![ety, ev]);
            v = Expr::app(v, refl);
        }
        self.close(&cur, &v, pos)?;
        let mut names = vec![x.to_string()];
        if let Some(h) = h {
            names.push(h.to_string());
        }
        names.extend(at.iter().cloned());
        let mut cur = ng;
        for n in &names {
            cur = self.intro1(&cur, Some(n), pos)?;
        }
        Ok(vec![cur])
    }

    /// `a ∈ l` from the shape of `l`: `a` is an element of a `::` list, or
    /// a hypothesis says so, through `++` (a search that backtracks).
    fn mem_closer(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        if self.st.env.get("List.mem_append_right").is_none() {
            return err(pos, "");
        }
        if self.mem_search(g, 0, pos) {
            Ok(())
        } else {
            err(pos, "")
        }
    }

    fn mem_search(&mut self, g: &Goal, depth: usize, pos: Pos) -> bool {
        if depth > 64 {
            return false;
        }
        self.enter(g);
        let ty = self.goal_ty(g);
        let (h, _) = ty.unfold_apps();
        if !matches!(
            h.const_name().map(|n| &**n),
            Some("Membership.mem" | "List.Mem")
        ) {
            return false;
        }
        let t = |kind| Tactic { kind, pos };
        let hole = ast::Expr {
            pos,
            kind: ast::ExprKind::Hole,
        };
        let app = |f: &str, n: usize| ast::Expr {
            pos,
            kind: ast::ExprKind::App(
                Box::new(ident(f, pos)),
                (0..n).map(|_| ast::Arg::Pos(hole.clone())).collect(),
            ),
        };
        let steps: Vec<(Tactic, bool)> = vec![
            (t(TacticKind::Assumption), false),
            (t(TacticKind::Exact(app("List.Mem.head", 1))), false),
            (t(TacticKind::Apply(ident("List.Mem.tail", pos))), true),
            (t(TacticKind::Apply(app("List.mem_append_left", 1))), true),
            (t(TacticKind::Apply(app("List.mem_append_right", 1))), true),
        ];
        let saved = (self.m.live.clone(), self.scope.clone());
        for (tac, sub) in steps {
            let mk = self.m.mark();
            let mut goals = vec![g.clone()];
            let ok = self
                .run_tacs(std::slice::from_ref(&tac), &mut goals)
                .is_ok()
                && if sub {
                    goals.len() == 1 && {
                        let ng = goals[0].clone();
                        self.mem_search(&ng, depth + 1, pos)
                    }
                } else {
                    goals.is_empty()
                };
            self.m.live = saved.0.clone();
            self.scope = saved.1.clone();
            if ok {
                return true;
            }
            self.m.rollback(mk);
        }
        false
    }

    fn target_of(&mut self, g: &Goal, at: Option<&str>) -> Expr {
        match at {
            None => self.goal_ty(g),
            Some(h) => {
                let saved = self.scope.clone();
                self.scope = g.scope.clone();
                let r = self
                    .lookup_hyp(h)
                    .map(|x| {
                        self.m
                            .instantiate(&self.m.locals[&Meta::fvar_id(&x)].ty.clone())
                    })
                    .unwrap_or_else(|| Expr::sort(Level::Zero));
                self.scope = saved;
                r
            }
        }
    }

    /// `ring`: `lhs = rhs` over `Nat` that holds in every commutative
    /// semiring. Both sides become `Ring.Term`s over shared atoms; the proof
    /// is `Ring.prove ctx l r rfl`, whose boolean comparison of normal forms
    /// the kernel evaluates.
    fn tac_ring(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        if self.st.env.get("Ring.prove").is_none() {
            return err(pos, "`ring` needs `import Std.Ring`");
        }
        self.enter(g);
        // β-redexes `(fun s => e) t` as `e[t/s]`, not atoms (leemath #44).
        let ty = beta_deep(&self.m.instantiate(&self.goal_ty(g)));
        let (h, args) = ty.unfold_apps();
        let is_int = |e: &Expr| e.const_name().map(|n| &**n) == Some("Int");
        if h.const_name().map(|n| &**n) == Some("Eq")
            && args.len() == 3
            && is_int(&args[0])
            && self.st.env.get("Ring.iprove").is_some()
        {
            return self.tac_ring_int(g, &args[1], &args[2], pos);
        }
        if h.const_name().map(|n| &**n) == Some("Eq")
            && args.len() == 3
            && !self.is_nat(&args[0])
            && self.st.env.get("Ring.rprove").is_some()
        {
            let rty = self.m.instantiate(&args[0]);
            if let Some(r) = self.tac_ring_comm(g, &rty, &args[1], &args[2], pos)? {
                return r;
            }
        }
        if h.const_name().map(|n| &**n) != Some("Eq") || args.len() != 3 || !self.is_nat(&args[0]) {
            return err(
                pos,
                "`ring`: the goal is not an equation over `Nat`, `Int` or a commutative ring (`CommRing`, `import Std.CommRing`)",
            );
        }
        let (l, r) = (self.m.instantiate(&args[1]), self.m.instantiate(&args[2]));
        let mut atoms: Vec<Expr> = Vec::new();
        let (tl, tr) = {
            let mut same = |a: &Expr, b: &Expr| self.omega_same(a, b, pos);
            let tl = ring_reify(&l, &mut atoms, &mut same);
            let tr = ring_reify(&r, &mut atoms, &mut same);
            (tl, tr)
        };
        let nat = Expr::cnst("Nat".into(), vec![]);
        let mut ctx = Expr::app(
            Expr::cnst("List.nil".into(), vec![Level::Zero]),
            nat.clone(),
        );
        for a in atoms.iter().rev() {
            ctx = Expr::apps(
                Expr::cnst("List.cons".into(), vec![Level::Zero]),
                [nat.clone(), a.clone(), ctx],
            );
        }
        let bool_ = Expr::cnst("Bool".into(), vec![]);
        let refl = self.mk_app_const(
            "Eq.refl",
            vec![Level::succ(Level::Zero)],
            vec![bool_, Expr::cnst("Bool.true".into(), vec![])],
        );
        // Compare the normal forms here, so that a false equation is a
        // `ring` error and not a kernel one.
        let cmp = self.mk_app_const(
            "Ring.pbeq",
            vec![],
            vec![
                self.mk_app_const("Ring.norm", vec![], vec![tl.clone()]),
                self.mk_app_const("Ring.norm", vec![], vec![tr.clone()]),
            ],
        );
        let equal = matches!(
            self.defeq(&cmp, &Expr::cnst("Bool.true".into(), vec![]), pos),
            Ok(true)
        );
        let proof = self.mk_app_const("Ring.prove", vec![], vec![ctx, tl, tr, refl]);
        let r = if equal {
            self.close(g, &proof, pos)
        } else {
            err(pos, "")
        };
        r.or_else(|_| {
            err(
                pos,
                "`ring`: the two sides have different normal forms as polynomials over `Nat` (subtraction, division and `%` are atoms)",
            )
        })
    }

    /// `ring` over a type `R` with a `CommRing R` instance: both sides as
    /// `Ring.ITerm`s over atoms in `R`, compared as polynomials with integer
    /// coefficients (`Ring.rprove`). `None` when `R` has no such instance.
    fn tac_ring_comm(
        &mut self,
        g: &Goal,
        rty: &Expr,
        l: &Expr,
        r: &Expr,
        pos: Pos,
    ) -> EResult<Option<EResult<()>>> {
        let sort = self.infer(rty, pos)?;
        let sort = self.whnf(&sort, pos)?;
        let Kind::Sort(Level::Succ(u)) = sort.kind() else {
            return Ok(None);
        };
        let u = (**u).clone();
        let live = self.m.live.clone();
        let mut insts = Vec::new();
        for class in ["Add", "Mul", "Neg", "Sub", "IntCast"] {
            let goal = Expr::app(Expr::cnst(class.into(), vec![u.clone()]), rty.clone());
            match self.synth(&goal, &live, 0, pos)? {
                Some(i) => insts.push(i),
                None => return Ok(None),
            }
        }
        let cr = Expr::apps(
            Expr::cnst("CommRing".into(), vec![u.clone()]),
            std::iter::once(rty.clone()).chain(insts.iter().cloned()),
        );
        let Some(cri) = self.synth(&cr, &live, 0, pos)? else {
            return Ok(None);
        };
        let (l, r) = (
            beta_deep(&self.m.instantiate(l)),
            beta_deep(&self.m.instantiate(r)),
        );
        // `let` values in, as Lean's `ring` sees them.
        let (l, r) = (self.zeta_locals(&l), self.zeta_locals(&r));
        let mut atoms: Vec<Expr> = Vec::new();
        let opaque = self.ring_opaque_nums(rty, &insts[4], &u, &[&l, &r], pos);
        // A numeral that is `((k : Int) : R)` only by a theorem
        // (`intCast_zero : ((0 : Int) : R) = 0`, in a ring whose `0` is its
        // own): rewritten with it first.
        if !opaque.is_empty() {
            let before = self.m.instantiate(&self.goal_ty(g));
            for name in self.ring_cast_lemmas() {
                let mk = self.m.mark();
                let (pi0, pb0) = (self.pending_inst.len(), self.pending_by.len());
                let rule = ast::RwRule {
                    rev: true,
                    e: ident(&name, pos),
                };
                if let Ok(Some(ng)) = self.rewrite(g, &rule, None, pos) {
                    let t = self.m.instantiate(&self.goal_ty(&ng));
                    let (h, args) = t.unfold_apps();
                    if t != before && h.const_name().map(|n| &**n) == Some("Eq") && args.len() == 3
                    {
                        if let Ok(Some(Ok(()))) =
                            self.tac_ring_comm(&ng, rty, &args[1], &args[2], pos)
                        {
                            return Ok(Some(Ok(())));
                        }
                    }
                }
                self.m.rollback(mk);
                self.pending_inst.truncate(pi0);
                self.pending_by.truncate(pb0);
            }
        }
        let (tl, tr) = {
            let mut same = |a: &Expr, b: &Expr| {
                a == b || self.lin_atom_same(a, b, pos) || self.omega_same(a, b, pos)
            };
            let tl = comm_ring_reify(&l, rty, &opaque, &mut atoms, &mut same);
            let tr = comm_ring_reify(&r, rty, &opaque, &mut atoms, &mut same);
            (tl, tr)
        };
        let mut ctx = Expr::app(Expr::cnst("List.nil".into(), vec![u.clone()]), rty.clone());
        for a in atoms.iter().rev() {
            ctx = Expr::apps(
                Expr::cnst("List.cons".into(), vec![u.clone()]),
                [rty.clone(), a.clone(), ctx],
            );
        }
        let side = |t: &Expr| {
            Expr::app(
                Expr::cnst("Ring.iclean".into(), vec![]),
                Expr::app(Expr::cnst("Ring.inorm".into(), vec![]), t.clone()),
            )
        };
        let cmp = self.mk_app_const("Ring.ipbeq", vec![], vec![side(&tl), side(&tr)]);
        let tt = Expr::cnst("Bool.true".into(), vec![]);
        let equal = self.read_logged(|s| matches!(s.defeq(&cmp, &tt, pos), Ok(true)));
        if !equal {
            return Ok(Some(err(
                pos,
                format!(
                    "`ring`: the two sides have different normal forms as polynomials over `{}` (division and `⁻¹` are atoms)",
                    self.show(rty)
                ),
            )));
        }
        let bool_ = Expr::cnst("Bool".into(), vec![]);
        let refl = self.mk_app_const("Eq.refl", vec![Level::succ(Level::Zero)], vec![bool_, tt]);
        let mut pargs = vec![rty.clone()];
        pargs.extend(insts);
        pargs.extend([cri, ctx, tl, tr, refl]);
        let proof = Expr::apps(Expr::cnst("Ring.rprove".into(), vec![u]), pargs);
        // Numerals (`(2 : R)` against `((2 : Int) : R)`) meet through the
        // instances: every definition unfolds, recorded for the kernel.
        let mk = self.m.mark();
        if self.close(g, &proof, pos).is_ok() {
            return Ok(Some(Ok(())));
        }
        self.m.rollback(mk);
        Ok(Some(self.read_logged(|s| s.close(g, &proof, pos))))
    }

    /// Theorems (or axioms) `((k : Int) : R) = n` with `n` a numeral of `R`'s own
    /// (`Zero.zero`, `One.one`, `OfNat.ofNat`).
    fn ring_cast_lemmas(&self) -> Vec<String> {
        let mut out = Vec::new();
        for n in self.st.env.order() {
            let Some(d) = self.st.env.get(n) else {
                continue;
            };
            if !matches!(
                d.kind,
                lee_core::env::DeclKind::Theorem { .. } | lee_core::env::DeclKind::Axiom
            ) {
                continue;
            }
            let mut t = &d.ty;
            while let Kind::Pi(_, _, b) = t.kind() {
                t = b;
            }
            let (h, args) = t.unfold_apps();
            if h.const_name().map(|n| &**n) != Some("Eq") || args.len() != 3 {
                continue;
            }
            let lh = args[1].unfold_apps().0;
            let rh = args[2].unfold_apps().0;
            if lh.const_name().map(|n| &**n) == Some("IntCast.intCast")
                && matches!(
                    rh.const_name().map(|n| &**n),
                    Some("Zero.zero" | "One.one" | "OfNat.ofNat")
                )
            {
                out.push(n.to_string());
            }
        }
        out
    }

    /// The numerals over `rty` in `es` (`OfNat.ofNat`, `Zero.zero`,
    /// `One.one`) that are not `((k : Int) : rty)` by definition: `ring`
    /// treats them as atoms (a carrier whose `0`, `1` or `OfNat` instances
    /// are not defined through `IntCast`).
    fn ring_opaque_nums(
        &mut self,
        rty: &Expr,
        intcast: &Expr,
        u: &Level,
        es: &[&Expr],
        pos: Pos,
    ) -> Vec<Expr> {
        let mut nums: Vec<(Expr, u64)> = Vec::new();
        fn walk(e: &Expr, rty: &Expr, out: &mut Vec<(Expr, u64)>) {
            let (h, args) = e.unfold_apps();
            let k = match (h.const_name().map(|n| &**n), args.len()) {
                (Some("OfNat.ofNat"), 3) if &args[0] == rty => nat_lit(&args[1]),
                (Some("Zero.zero"), 2) if &args[0] == rty => Some(0),
                (Some("One.one"), 2) if &args[0] == rty => Some(1),
                _ => None,
            };
            if let Some(k) = k {
                if !out.iter().any(|(x, _)| x == e) {
                    out.push((e.clone(), k));
                }
                return;
            }
            for a in &args {
                walk(a, rty, out);
            }
        }
        for e in es {
            walk(e, rty, &mut nums);
        }
        let mut opaque = Vec::new();
        for (e, k) in nums {
            let cast = Expr::apps(
                Expr::cnst("IntCast.intCast".into(), vec![u.clone()]),
                [
                    rty.clone(),
                    intcast.clone(),
                    Expr::app(
                        Expr::cnst("Int.ofNat".into(), vec![]),
                        Expr::nat(lee_core::bignum::BigNat::from_u64(k)),
                    ),
                ],
            );
            let mk = self.m.mark();
            let mut ok = matches!(self.defeq(&e, &cast, pos), Ok(true));
            self.m.rollback(mk);
            if !ok {
                // A numeral that is `((k : Int) : R)` only through a
                // definition (a cast defined by recursion, behind an
                // instance): unfolded here, and recorded for the kernel.
                ok = self.defeq_unfolding(&e, &cast, pos);
            }
            if !ok {
                opaque.push(e);
            }
        }
        opaque
    }

    /// `a =?= b` with every definition unfolding, within a step budget;
    /// on success the definitions unfolded are recorded for the kernel.
    fn defeq_unfolding(&mut self, a: &Expr, b: &Expr, pos: Pos) -> bool {
        let mk = self.m.mark();
        let saved_all = std::mem::replace(&mut self.m.unfold_all, true);
        let saved_log = std::mem::take(&mut *self.m.unfold_log.borrow_mut());
        let saved = self.m.fuel_left();
        let budget = saved.min(RW_MATCH_BUDGET);
        self.m.set_fuel(budget);
        let ok = matches!(self.defeq(a, b, pos), Ok(true));
        let used_fuel = budget.saturating_sub(self.m.fuel_left());
        self.m.set_fuel(saved.saturating_sub(used_fuel));
        self.m.unfold_all = saved_all;
        let used: Vec<Name> = std::mem::replace(&mut *self.m.unfold_log.borrow_mut(), saved_log);
        self.m.rollback(mk);
        if ok {
            for n in used {
                if !self.m.unfold.contains(&n) {
                    self.m.unfold.push(n.clone());
                }
                self.st.tac_unfold.borrow_mut().push(n);
            }
        }
        ok
    }

    /// From `pf : s ≠ 0`, a proof of `a ≠ 0` when `a` is `s` or a factor of it.
    fn fs_factor(&mut self, s: &Expr, pf: Expr, a: &Expr, rty: &Expr) -> Option<Expr> {
        if s == a {
            return Some(pf);
        }
        let (h, args) = s.unfold_apps();
        if h.const_name().map(|n| &**n) == Some("Mul.mul") && args.len() == 4 && &args[0] == rty {
            let (x, y) = (args[2].clone(), args[3].clone());
            let pl = self.mk_app_const(
                "Rat.fs_left_ne",
                vec![],
                vec![x.clone(), y.clone(), pf.clone()],
            );
            if let Some(p) = self.fs_factor(&x, pl, a, rty) {
                return Some(p);
            }
            let pr = self.mk_app_const("Rat.fs_right_ne", vec![], vec![x, y.clone(), pf]);
            return self.fs_factor(&y, pr, a, rty);
        }
        None
    }

    /// A proof of `a ≠ 0`: a fact, a product or negation of such, or a
    /// positive numeral.
    fn fs_nonzero(
        &mut self,
        a: &Expr,
        rty: &Expr,
        facts: &[(Expr, Expr)],
        depth: u32,
    ) -> Option<Expr> {
        for (pf, ty) in facts {
            let ty = beta_deep(ty);
            let (fh, fa) = ty.unfold_apps();
            let eq = match (fh.const_name().map(|n| &**n), fa.len()) {
                (Some("Ne"), 3) => Some(fa.clone()),
                (Some("Not"), 1) => {
                    let (h2, a2) = fa[0].unfold_apps();
                    (h2.const_name().map(|n| &**n) == Some("Eq") && a2.len() == 3).then_some(a2)
                }
                _ => None,
            };
            let Some(eq) = eq else { continue };
            if &eq[0] != rty {
                continue;
            }
            let mut dummy = Vec::new();
            let z = fs_reify(&eq[2], rty, &mut dummy, &mut |x: &Expr, y: &Expr| x == y);
            if !z.is_empty() {
                continue;
            }
            // `a` itself, or a factor of a product known nonzero.
            if let Some(p) = self.fs_factor(&eq[1], pf.clone(), a, rty) {
                return Some(p);
            }
        }
        if depth == 0 {
            return None;
        }
        let (h, args) = a.unfold_apps();
        match (h.const_name().map(|n| &**n), args.len()) {
            (Some("Mul.mul"), 4) if &args[0] == rty => {
                let px = self.fs_nonzero(&args[2], rty, facts, depth - 1)?;
                let py = self.fs_nonzero(&args[3], rty, facts, depth - 1)?;
                Some(self.mk_app_const(
                    "Rat.fs_mul_ne",
                    vec![],
                    vec![args[2].clone(), args[3].clone(), px, py],
                ))
            }
            (Some("Neg.neg"), 3) if &args[0] == rty => {
                let px = self.fs_nonzero(&args[2], rty, facts, depth - 1)?;
                Some(self.mk_app_const("Rat.neg_ne_zero", vec![], vec![args[2].clone(), px]))
            }
            (Some("OfNat.ofNat"), 3) if &args[0] == rty => {
                let k = nat_lit(&args[1])?;
                if k == 0 {
                    return None;
                }
                let km1 = Expr::nat(lee_core::bignum::BigNat::from_u64(k - 1));
                Some(self.mk_app_const("Rat.fs_lit_ne", vec![], vec![km1]))
            }
            _ => None,
        }
    }

    /// `field_simp`: for `L = R` over `Rat` whose `a⁻¹`s have `a ≠ 0`
    /// among the hypotheses, the goal `L = R + Σ qᵢ * (aᵢ * aᵢ⁻¹ - 1)`,
    /// a polynomial identity (`ring` proves it). The `qᵢ` come from
    /// dividing `L - R` by the `aᵢ * aᵢ⁻¹ - 1`; each added term is `0`
    /// (`Rat.fs_term`) and is dropped again (`Rat.fs_drop`).
    fn tac_field_simp(&mut self, g: &Goal, extra: &[ast::Expr], pos: Pos) -> EResult<Goal> {
        self.enter(g);
        if self.st.env.get("Rat.fs_drop").is_none() {
            return err(pos, "`field_simp` needs `import Std.Rat`");
        }
        // `(a * b)⁻¹` and `(-a)⁻¹` first to `a⁻¹ * b⁻¹` and `-a⁻¹`: every
        // inverse is then of an atom-like term.
        let pushed = {
            let rules: Vec<ast::RwRule> = ["Rat.div_def", "Rat.mul_inv", "Rat.inv_neg"]
                .iter()
                .map(|n| ast::RwRule {
                    rev: false,
                    e: ident(n, pos),
                })
                .collect();
            let mk = self.m.mark();
            match self.tac_simp(g, true, &rules, None, pos) {
                Ok(gs) if gs.len() == 1 => Some(gs[0].clone()),
                _ => {
                    self.m.rollback(mk);
                    None
                }
            }
        };
        let g0 = pushed.unwrap_or_else(|| g.clone());
        let g = &g0;
        self.enter(g);
        let gty = self.m.instantiate(&self.goal_ty(g));
        let gty = beta_deep(&gty);
        let (h, args) = gty.unfold_apps();
        let rty = Expr::cnst("Rat".into(), vec![]);
        if h.const_name().map(|n| &**n) != Some("Eq") || args.len() != 3 || args[0] != rty {
            return err(pos, "`field_simp`: the goal must be an equation over `Rat`");
        }
        let (mut l, mut r) = (self.zeta_locals(&args[1]), self.zeta_locals(&args[2]));
        // `a / b` is `a * b⁻¹` (by definition): rewrite it so.
        let mut g = g.clone();
        if fs_has_div(&l, &rty) || fs_has_div(&r, &rty) {
            let sort = self.infer(&rty, pos)?;
            let sort = self.whnf(&sort, pos)?;
            let Kind::Sort(Level::Succ(u)) = sort.kind() else {
                return err(pos, "`field_simp`: internal error (universe)");
            };
            let u = (**u).clone();
            let live = self.m.live.clone();
            let mut di = Vec::new();
            for class in ["Mul", "Inv"] {
                let goal = Expr::app(Expr::cnst(class.into(), vec![u.clone()]), rty.clone());
                match self.synth(&goal, &live, 0, pos)? {
                    Some(i) => di.push(i),
                    None => return err(pos, format!("`field_simp`: no `{class} Rat` instance")),
                }
            }
            let mk_div = |a: Expr, b: Expr| {
                let inv = Expr::apps(
                    Expr::cnst("Inv.inv".into(), vec![u.clone()]),
                    [rty.clone(), di[1].clone(), b],
                );
                Expr::apps(
                    Expr::cnst("Mul.mul".into(), vec![u.clone()]),
                    [rty.clone(), di[0].clone(), a, inv],
                )
            };
            l = fs_undiv(&l, &rty, &mk_div);
            r = fs_undiv(&r, &rty, &mk_div);
            let eq = Expr::apps(h.clone(), [rty.clone(), l.clone(), r.clone()]);
            let ng = self.new_goal(eq);
            let mk = self.m.mark();
            if self.close(&g, &ng.hole.clone(), pos).is_err() {
                self.m.rollback(mk);
                let hole = ng.hole.clone();
                self.read_logged(|s| s.close(&g, &hole, pos))?;
            }
            g = ng;
            self.enter(&g);
        }
        let g = &g;
        // Facts `a ≠ 0`: the hypotheses and the given terms.
        let mut facts: Vec<(Expr, Expr)> = Vec::new();
        for id in self.m.live.clone() {
            let ty = self.m.instantiate(&self.m.locals[&id].ty.clone());
            facts.push((Expr::fvar(id), ty));
        }
        for e in extra {
            let (v, _) = self.elab(e, None)?;
            self.synthesize(false)?;
            let v = self.m.instantiate(&v);
            let ty = self.infer(&v, pos)?;
            facts.push((v, self.m.instantiate(&ty)));
        }
        let mut atoms: Vec<Expr> = Vec::new();
        let mut same = |a: &Expr, b: &Expr| a == b;
        let pl = fs_reify(&l, &rty, &mut atoms, &mut same);
        let pr = fs_reify(&r, &rty, &mut atoms, &mut same);
        let mut p = fs_add(&pl, &fs_neg(&pr));
        // The inverses: atom index, `a`, `a`'s polynomial, proof of `a ≠ 0`.
        let mut invs: Vec<(usize, Expr, FPoly, Expr)> = Vec::new();
        let mut i = 0;
        while i < atoms.len() {
            let at = atoms[i].clone();
            let (ah, aargs) = at.unfold_apps();
            if ah.const_name().map(|n| &**n) == Some("Inv.inv")
                && aargs.len() == 3
                && aargs[0] == rty
            {
                let a = aargs[2].clone();
                let pa = fs_reify(&a, &rty, &mut atoms, &mut same);
                let proof = self.fs_nonzero(&a, &rty, &facts, 3);
                if let Some(pf) = proof {
                    invs.push((i, a, pa, pf));
                }
            }
            i += 1;
        }
        if invs.is_empty() {
            return err(
                pos,
                "`field_simp`: no `a⁻¹` in the goal with `a ≠ 0` among the hypotheses",
            );
        }
        let inv_atoms: Vec<usize> = invs.iter().map(|x| x.0).collect();
        let key = |m: &Vec<u32>| {
            let inv: u32 = inv_atoms
                .iter()
                .map(|&j| m.get(j).copied().unwrap_or(0))
                .sum();
            let tot: u32 = m.iter().sum();
            (inv, tot, m.clone())
        };
        // Divisors `a * a⁻¹ - 1` and their leading terms.
        let divs: Vec<FPoly> = invs
            .iter()
            .map(|(j, _, pa, _)| fs_add(&fs_mul(pa, &fs_var(*j)), &fs_const(-1)))
            .collect();
        let lead = |q: &FPoly| {
            q.iter()
                .max_by_key(|(m, _)| key(m))
                .map(|(m, c)| (m.clone(), *c))
        };
        let lts: Vec<(Vec<u32>, i128)> = divs.iter().map(|d| lead(d).unwrap()).collect();
        let mut quots: Vec<FPoly> = vec![FPoly::new(); divs.len()];
        let mut steps = 0;
        while let Some((m, c)) = lead(&p) {
            steps += 1;
            if steps > 10_000 {
                break;
            }
            let mut done = false;
            for (j, (lm, lc)) in lts.iter().enumerate() {
                let divides = lm
                    .iter()
                    .enumerate()
                    .all(|(k, e)| m.get(k).copied().unwrap_or(0) >= *e);
                if divides && *lc != 0 && c % lc == 0 {
                    let mono: Vec<u32> = (0..m.len().max(lm.len()))
                        .map(|k| m.get(k).copied().unwrap_or(0) - lm.get(k).copied().unwrap_or(0))
                        .collect();
                    let t = fs_trim(FPoly::from([(mono, c / lc)]));
                    quots[j] = fs_add(&quots[j], &t);
                    p = fs_add(&p, &fs_neg(&fs_mul(&t, &divs[j])));
                    done = true;
                    break;
                }
            }
            if !done {
                return err(
                    pos,
                    "`field_simp`: the two sides do not agree once each `a * a⁻¹` is `1`",
                );
            }
        }
        // The `qᵢ` as terms, with the instances `ring` reads.
        let sort = self.infer(&rty, pos)?;
        let sort = self.whnf(&sort, pos)?;
        let Kind::Sort(Level::Succ(u)) = sort.kind() else {
            return err(pos, "`field_simp`: internal error (universe)");
        };
        let u = (**u).clone();
        let live = self.m.live.clone();
        let mut insts = Vec::new();
        for class in ["Add", "Mul", "Neg", "NatCast"] {
            let goal = Expr::app(Expr::cnst(class.into(), vec![u.clone()]), rty.clone());
            match self.synth(&goal, &live, 0, pos)? {
                Some(i) => insts.push(i),
                None => return err(pos, format!("`field_simp`: no `{class} Rat` instance")),
            }
        }
        let op = |name: &str, inst: &Expr, xs: Vec<Expr>| {
            let mut a = vec![rty.clone(), inst.clone()];
            a.extend(xs);
            Expr::apps(Expr::cnst(name.into(), vec![u.clone()]), a)
        };
        let num = |k: u128| {
            op(
                "NatCast.natCast",
                &insts[3],
                vec![Expr::nat(lee_core::bignum::BigNat::from_u64(k as u64))],
            )
        };
        let mk_poly = |q: &FPoly| -> Expr {
            let mut acc: Option<Expr> = None;
            for (m, c) in q {
                let mut t: Option<Expr> = None;
                for (k, e) in m.iter().enumerate() {
                    for _ in 0..*e {
                        t = Some(match t {
                            None => atoms[k].clone(),
                            Some(x) => op("Mul.mul", &insts[1], vec![x, atoms[k].clone()]),
                        });
                    }
                }
                let a = c.unsigned_abs();
                let t = match t {
                    None => num(a),
                    Some(x) if a == 1 => x,
                    Some(x) => op("Mul.mul", &insts[1], vec![num(a), x]),
                };
                let t = if *c < 0 {
                    op("Neg.neg", &insts[2], vec![t])
                } else {
                    t
                };
                acc = Some(match acc {
                    None => t,
                    Some(x) => op("Add.add", &insts[0], vec![x, t]),
                });
            }
            acc.unwrap_or_else(|| num(0))
        };
        // `L = R + t₁ + … + tₖ`, then drop each `tᵢ`.
        let mut layers: Vec<(Expr, Expr)> = Vec::new();
        let mut rk = r.clone();
        let mut final_ty = None;
        for (j, (_, a, _, nz)) in invs.iter().enumerate() {
            if quots[j].is_empty() {
                continue;
            }
            let q = mk_poly(&quots[j]);
            let ht = self.mk_app_const("Rat.fs_term", vec![], vec![q, a.clone(), nz.clone()]);
            let hty = self.infer(&ht, pos)?;
            let hty = self.m.instantiate(&hty);
            let (_, ha) = hty.unfold_apps();
            let t = ha[1].clone();
            let f = self.mk_app_const("Rat.fs_drop", vec![], vec![l.clone(), rk.clone(), t]);
            let fty = self.infer(&f, pos)?;
            let fty = self.whnf(&self.m.instantiate(&fty), pos)?;
            let Kind::Pi(_, dom, _) = fty.kind() else {
                return err(pos, "`field_simp`: internal error (shape)");
            };
            let dom = dom.clone();
            let (_, da) = dom.unfold_apps();
            rk = da[2].clone();
            final_ty = Some(dom);
            layers.push((f, ht));
        }
        let Some(final_ty) = final_ty else {
            return err(
                pos,
                "`field_simp`: the two sides already agree as polynomials (use `ring`)",
            );
        };
        let ng = self.new_goal(final_ty);
        let mut pf = ng.hole.clone();
        for (f, ht) in layers.into_iter().rev() {
            pf = Expr::apps(f, [pf, ht]);
        }
        self.close(g, &pf, pos)?;
        Ok(ng)
    }

    /// `ring` over `Int`: both sides as `Ring.ITerm`s, whose positive and
    /// negative parts are compared as `Nat` polynomials (`Ring.iprove`).
    fn tac_ring_int(&mut self, g: &Goal, l: &Expr, r: &Expr, pos: Pos) -> EResult<()> {
        let (l, r) = (self.m.instantiate(l), self.m.instantiate(r));
        let mut atoms: Vec<Expr> = Vec::new();
        let (tl, tr) = {
            let mut same = |a: &Expr, b: &Expr| self.omega_same(a, b, pos);
            let tl = int_ring_reify(&l, &mut atoms, &mut same);
            let tr = int_ring_reify(&r, &mut atoms, &mut same);
            (tl, tr)
        };
        let int = Expr::cnst("Int".into(), vec![]);
        let mut ctx = Expr::app(
            Expr::cnst("List.nil".into(), vec![Level::Zero]),
            int.clone(),
        );
        for a in atoms.iter().rev() {
            ctx = Expr::apps(
                Expr::cnst("List.cons".into(), vec![Level::Zero]),
                [int.clone(), a.clone(), ctx],
            );
        }
        // With integer coefficients (`Ring.iprove2`); inside `Std.Int`,
        // before that is proved, through positive and negative parts.
        let coeffs = self.st.env.get("Ring.iprove2").is_some();
        let cmp = if coeffs {
            let side = |t: &Expr| {
                Expr::app(
                    Expr::cnst("Ring.iclean".into(), vec![]),
                    Expr::app(Expr::cnst("Ring.inorm".into(), vec![]), t.clone()),
                )
            };
            self.mk_app_const("Ring.ipbeq", vec![], vec![side(&tl), side(&tr)])
        } else {
            let part = |t: &Expr, sign: bool| {
                Expr::apps(
                    Expr::cnst("Ring.ITerm.part".into(), vec![]),
                    [
                        t.clone(),
                        Expr::cnst(if sign { "Bool.true" } else { "Bool.false" }.into(), vec![]),
                    ],
                )
            };
            let add =
                |a: Expr, b: Expr| Expr::apps(Expr::cnst("Ring.Term.add".into(), vec![]), [a, b]);
            let lhs = add(part(&tl, true), part(&tr, false));
            let rhs = add(part(&tr, true), part(&tl, false));
            self.mk_app_const(
                "Ring.pbeq",
                vec![],
                vec![
                    self.mk_app_const("Ring.norm", vec![], vec![lhs]),
                    self.mk_app_const("Ring.norm", vec![], vec![rhs]),
                ],
            )
        };
        // `Int` arithmetic on the coefficients: every definition unfolds,
        // and the declaration records which (for the kernel).
        let tt = Expr::cnst("Bool.true".into(), vec![]);
        let equal = self.read_logged(|s| matches!(s.defeq(&cmp, &tt, pos), Ok(true)));
        if !equal {
            return err(
                pos,
                "`ring`: the two sides have different normal forms as polynomials over `Int` (division and `%` are atoms)",
            );
        }
        let bool_ = Expr::cnst("Bool".into(), vec![]);
        let refl = self.mk_app_const(
            "Eq.refl",
            vec![Level::succ(Level::Zero)],
            vec![bool_, Expr::cnst("Bool.true".into(), vec![])],
        );
        let lemma = if coeffs {
            "Ring.iprove2"
        } else {
            "Ring.iprove"
        };
        let proof = self.mk_app_const(lemma, vec![], vec![ctx, tl.clone(), tr.clone(), refl]);
        // The goal is matched against the denotation in two cheap steps,
        // through the same polynomial with `Int`'s own operations: a goal
        // whose `*` comes through another instance (a `CommRing Int` of the
        // user's) can otherwise take very long to match, the denotation
        // being unfolded again and again.
        let (el, er) = (int_ring_rebuild(&tl, &atoms), int_ring_rebuild(&tr, &atoms));
        let eq = |a: &Expr, b: &Expr| {
            Expr::apps(
                Expr::cnst("Eq".into(), vec![Level::succ(Level::Zero)]),
                [Expr::cnst("Int".into(), vec![]), a.clone(), b.clone()],
            )
        };
        let canon = eq(&el, &er);
        let goal = eq(&l, &r);
        let as_ = |ty: Expr, p: Expr| {
            let b = lee_core::expr::Binder {
                name: "h".into(),
                mult: lee_core::expr::Mult::Many,
                info: lee_core::expr::BinderInfo::Default,
            };
            Expr::app(Expr::lam(b, ty, Expr::bvar(0)), p)
        };
        let proof = if self.defeq(&goal, &canon, pos)? {
            as_(goal, as_(canon, proof))
        } else {
            proof
        };
        self.close(g, &proof, pos)
    }

    /// `linarith`: proves `a < b`, `a ≤ b`, `a = b`, `¬p` or `False` over
    /// `Rat` from the linear facts among the hypotheses and `extra`: a
    /// nonnegative combination of them that is a contradiction `0 ≤ -k`
    /// (`k > 0`) or `0 < -k` (found by Fourier–Motzkin elimination; products
    /// of atoms are atoms), checked with `ring` (`Rat.lin_false_le`, …).
    /// Every `casesOn` (or other recursor) applied to a constructor
    /// reduced, with the beta steps that follow (Lean's `dsimp`: iota).
    fn iota_all(&mut self, e: &Expr, pos: Pos) -> EResult<Expr> {
        let e = match e.kind() {
            Kind::App(..) => {
                let (h, args) = e.unfold_apps();
                let h2 = self.iota_all(&h, pos)?;
                let mut a2 = Vec::with_capacity(args.len());
                for a in &args {
                    a2.push(self.iota_all(a, pos)?);
                }
                Expr::apps(h2, a2)
            }
            Kind::Lam(b, d, body) => {
                Expr::lam(b.clone(), self.iota_all(d, pos)?, self.iota_all(body, pos)?)
            }
            Kind::Pi(b, d, body) => {
                Expr::pi(b.clone(), self.iota_all(d, pos)?, self.iota_all(body, pos)?)
            }
            _ => return Ok(e.clone()),
        };
        let (h, _) = e.unfold_apps();
        let is_rec = h
            .const_name()
            .is_some_and(|n| n.ends_with(".casesOn") || n.ends_with(".rec"));
        if !is_rec {
            return Ok(e);
        }
        // `casesOn` is a definition over `rec`: unfold it once, then iota.
        let start = if h.const_name().is_some_and(|n| n.ends_with(".casesOn")) {
            match self.m.unfold_head(&e) {
                Some(u) => u,
                None => return Ok(e),
            }
        } else {
            e.clone()
        };
        let w = merr(pos, self.m.whnf_core(&start))?;
        if w.unfold_apps()
            .0
            .const_name()
            .is_some_and(|n| n.ends_with(".rec"))
        {
            // Stuck (the major premise is not a constructor): keep it.
            return Ok(e);
        }
        // Reduced: the result may hold more redexes.
        self.iota_all(&w, pos)
    }

    /// `conv => path… tactics`: the tactics prove `t = ?u` for the subterm
    /// `t` the path picks; the goal becomes the one with `t` replaced by
    /// `?u` (Lean's conversion mode, for `lhs`, `rhs`, `arg i`, `enter`,
    /// `ext x`, `pattern p` and `conv in p`).
    fn tac_conv(&mut self, g: &Goal, seq: &[Tactic], pos: Pos) -> EResult<Goal> {
        fn path(ts: &[Tactic], out: &mut Vec<CStep>) -> usize {
            let mut n = 0;
            for t in ts {
                match &t.kind {
                    TacticKind::ConvPath(c) => out.push(CStep::App(*c)),
                    TacticKind::ConvExt(xs) => out.extend(xs.iter().map(|x| CStep::Ext(x.clone()))),
                    TacticKind::ConvPattern(p) => out.push(CStep::Pat(p.clone())),
                    TacticKind::Paren(inner)
                        if inner
                            .iter()
                            .all(|x| matches!(x.kind, TacticKind::ConvPath(_))) =>
                    {
                        path(inner, out);
                    }
                    _ => break,
                }
                n += 1;
            }
            n
        }
        let mut steps = Vec::new();
        let n = path(seq, &mut steps);
        let rest = &seq[n..];
        self.enter(g);
        let target = self.m.instantiate(&self.goal_ty(g));
        let (new_target, heq) = self.conv_eq(&target, &steps, rest, pos)?;
        self.enter(g);
        let tl = merr(pos, self.m.sort_level(&target))?;
        // `heq : target = new_target` (an equation of propositions).
        let ng = self.new_goal(new_target.clone());
        let v = self.mk_app_const(
            "Eq.mpr",
            vec![tl],
            vec![target, new_target, heq, ng.hole.clone()],
        );
        self.close(g, &v, pos)?;
        Ok(ng)
    }

    /// For `conv`: `sub`, the subterm the steps pick rewritten by the
    /// tactics, and a proof that `sub` equals it.
    fn conv_eq(
        &mut self,
        sub: &Expr,
        steps: &[CStep],
        rest: &[Tactic],
        pos: Pos,
    ) -> EResult<(Expr, Expr)> {
        let alpha = self.infer(sub, pos)?;
        let alpha = self.m.instantiate(&alpha);
        let al = merr(pos, self.m.sort_level(&alpha))?;
        let Some((step, more)) = steps.split_first() else {
            // The tactics prove `sub = ?u`; what is left closes by `rfl`.
            let u = self.m.new_mvar(alpha.clone(), MOrigin::Natural);
            let eqty = self.mk_app_const("Eq", vec![al], vec![alpha, sub.clone(), u.clone()]);
            let saved = (self.m.live.clone(), self.scope.clone());
            let sg = self.new_goal(eqty);
            let mut goals = vec![sg.clone()];
            self.run_tacs(rest, &mut goals)?;
            for rg in goals {
                if self.tac_rfl(&rg, pos).is_err() {
                    return err(
                        pos,
                        format!("`conv`: unsolved goals\n{}", self.show_goal(&rg)),
                    );
                }
            }
            (self.m.live, self.scope) = saved;
            return Ok((self.m.instantiate(&u), self.m.instantiate(&sg.hole)));
        };
        match step {
            CStep::Ext(x) => {
                let w = merr(pos, self.m.whnf_core(sub))?;
                let Kind::Lam(b, dom, body) = w.kind() else {
                    return err(
                        pos,
                        format!("`conv`: `ext` needs a `fun`, not {}", self.show(sub)),
                    );
                };
                let (dom, body) = (dom.clone(), body.clone());
                let saved = (self.m.live.clone(), self.scope.clone());
                let xv = self.m.push_local(x, dom.clone(), None, b.info);
                self.scope.push((x.clone(), xv.clone()));
                let inner = body.instantiate1(&xv);
                let r = self.conv_eq(&inner, more, rest, pos);
                let (ni, pi) = match r {
                    Ok(v) => v,
                    Err(e) => {
                        (self.m.live, self.scope) = saved;
                        return Err(e);
                    }
                };
                let beta = self.infer(&inner, pos)?;
                let beta = self.m.instantiate(&beta);
                let bl = merr(pos, self.m.sort_level(&beta))?;
                let xs = std::slice::from_ref(&xv);
                // Keep the binder's own name, so that an unchanged body
                // gives back the same term.
                let new_sub = match self.m.mk_lam(xs, ni).kind() {
                    Kind::Lam(_, d, bd) => Expr::lam(b.clone(), d.clone(), bd.clone()),
                    _ => unreachable!(),
                };
                let bfam = self.m.mk_lam(xs, beta);
                let h = self.m.mk_lam(xs, pi);
                (self.m.live, self.scope) = saved;
                let dl = merr(pos, self.m.sort_level(&dom))?;
                let pf = self.mk_app_const(
                    "funext",
                    vec![dl, bl],
                    vec![dom, bfam, w.clone(), new_sub.clone(), h],
                );
                Ok((new_sub, pf))
            }
            CStep::App(_) | CStep::Pat(_) => {
                let idxs = match step {
                    CStep::App(st) => vec![self.conv_arg(sub, *st, pos)?],
                    CStep::Pat(p) => self.conv_find(sub, p, pos)?,
                    CStep::Ext(_) => unreachable!(),
                };
                let mut child = sub.clone();
                for &i in &idxs {
                    child = child.unfold_apps().1[i].clone();
                }
                let (nc, hc) = self.conv_eq(&child, more, rest, pos)?;
                fn rebuild(e: &Expr, idxs: &[usize], x: &Expr) -> Expr {
                    let Some((&i, more)) = idxs.split_first() else {
                        return x.clone();
                    };
                    let (h, mut args) = e.unfold_apps();
                    args[i] = rebuild(&args[i], more, x);
                    Expr::apps(h, args)
                }
                let cty = self.infer(&child, pos)?;
                let cty = self.m.instantiate(&cty);
                let cl = merr(pos, self.m.sort_level(&cty))?;
                let z = self
                    .m
                    .push_local("z✝", cty.clone(), None, BinderInfo::Default);
                let body = rebuild(sub, &idxs, &z);
                let motive = self.m.mk_lam(std::slice::from_ref(&z), body.clone());
                let new_sub = body.abstract_fvars(&[Meta::fvar_id(&z)]).instantiate1(&nc);
                let ok = self
                    .m
                    .type_correct_at(&body, Meta::fvar_id(&z))
                    .unwrap_or(false);
                self.m.pop_locals(1);
                if !ok || self.infer(&motive, pos).is_err() {
                    return err(pos, "`conv`: the motive is not type correct");
                }
                let pf = self.mk_app_const(
                    "congrArg",
                    vec![cl, al],
                    vec![cty, alpha, child, nc, motive, hc],
                );
                Ok((new_sub, pf))
            }
        }
    }

    /// The argument position `lhs`, `rhs` or `arg k` picks in `cur`.
    fn conv_arg(&mut self, cur: &Expr, st: ast::ConvStep, pos: Pos) -> EResult<usize> {
        let (h, args) = cur.unfold_apps();
        let na = args.len();
        match st {
            ast::ConvStep::Lhs if na >= 2 => Ok(na - 2),
            ast::ConvStep::Rhs if na >= 1 => Ok(na - 1),
            ast::ConvStep::Arg(k) => {
                let mut ty = self.infer(&h, pos)?;
                let mut seen = 0;
                for (j, a) in args.iter().enumerate() {
                    let w = self.whnf(&ty, pos)?;
                    let Kind::Pi(b, _, body) = w.kind() else {
                        break;
                    };
                    if b.info == BinderInfo::Default {
                        seen += 1;
                        if seen == k {
                            return Ok(j);
                        }
                    }
                    ty = body.instantiate1(a);
                }
                err(
                    pos,
                    format!("`conv`: `arg {k}` does not exist in {}", self.show(cur)),
                )
            }
            _ => err(
                pos,
                format!(
                    "`conv`: {} is not an application of a relation",
                    self.show(cur)
                ),
            ),
        }
    }

    /// `pattern p`: the argument positions down to the first subterm of
    /// `e` (outside binders, outermost first) that `p` matches.
    fn conv_find(&mut self, e: &Expr, p: &ast::Expr, pos: Pos) -> EResult<Vec<usize>> {
        let (pv, _) = self.elab(p, None)?;
        let pv = self.m.instantiate(&pv);
        let (ph, pargs) = pv.unfold_apps();
        fn go(
            s: &mut Elab,
            e: &Expr,
            pv: &Expr,
            ph: &Expr,
            np: usize,
            path: &mut Vec<usize>,
        ) -> bool {
            let (h, args) = e.unfold_apps();
            if h == *ph && args.len() == np {
                let mk = s.m.mark();
                if s.m.is_def_eq(e, pv) == Ok(true) {
                    return true;
                }
                s.m.rollback(mk);
            } else if np == 0 && e == pv {
                return true;
            }
            for (i, a) in args.iter().enumerate() {
                path.push(i);
                if go(s, a, pv, ph, np, path) {
                    return true;
                }
                path.pop();
            }
            false
        }
        let mut path = Vec::new();
        if go(self, e, &pv, &ph, pargs.len(), &mut path) {
            Ok(path)
        } else {
            err(
                pos,
                format!("`conv`: no subterm matches {}", self.show(&pv)),
            )
        }
    }

    /// `0 < e` over `Nat`: products and powers of positive terms, sums with
    /// a positive side, and what `omega` proves.
    fn pos_nat(&mut self, e: &Expr, pos: Pos, depth: u32) -> Option<Expr> {
        let c = |n: &str| Expr::cnst(n.into(), vec![]);
        let (h, args) = e.unfold_apps();
        let hn = h.const_name().map(|n| n.to_string()).unwrap_or_default();
        let nat = c("Nat");
        let bin = match (hn.as_str(), args.len()) {
            ("HMul.hMul" | "HAdd.hAdd" | "HPow.hPow", 6) if args[0] == nat => {
                let k = match hn.as_str() {
                    "HMul.hMul" => "Mul.mul",
                    "HAdd.hAdd" => "Add.add",
                    _ => "Pow.pow",
                };
                Some((k, args[4].clone(), args[5].clone()))
            }
            ("Mul.mul" | "Add.add" | "Pow.pow", 4) if args[0] == nat => {
                Some((hn.as_str(), args[2].clone(), args[3].clone()))
            }
            _ => None,
        };
        if depth > 0 {
            match bin {
                Some(("Mul.mul", a, b)) => {
                    let pa = self.pos_nat(&a, pos, depth - 1)?;
                    let pb = self.pos_nat(&b, pos, depth - 1)?;
                    return Some(Expr::apps(c("Nat.pos_mul"), [a, b, pa, pb]));
                }
                Some(("Pow.pow", a, k)) => {
                    let pa = self.pos_nat(&a, pos, depth - 1)?;
                    return Some(Expr::apps(c("Nat.pos_pow"), [a, pa, k]));
                }
                _ => {}
            }
        }
        // `omega`, with nonlinear subterms as atoms.
        let goal = Expr::app(c("Nat.pos_goal"), e.clone());
        if let Ok(t) = self.infer(&goal, pos) {
            if let Ok(t) = self.whnf(&t, pos) {
                if let Kind::Pi(_, dom, _) = t.kind() {
                    let mk = self.m.mark();
                    let ng = self.new_goal(dom.clone());
                    if self.tac_omega(&ng, pos).is_ok() {
                        return Some(self.m.instantiate(&ng.hole));
                    }
                    self.m.rollback(mk);
                }
            }
        }
        if depth > 0 {
            if let Some(("Add.add", a, b)) = bin {
                if let Some(pa) = self.pos_nat(&a, pos, depth - 1) {
                    return Some(Expr::apps(c("Nat.pos_add_left"), [a, b, pa]));
                }
                let pb = self.pos_nat(&b, pos, depth - 1)?;
                return Some(Expr::apps(c("Nat.pos_add_right"), [a, b, pb]));
            }
        }
        None
    }

    /// `positivity`: over `Nat` structurally (`pos_nat`); over `Int` and
    /// `Rat`, each product (and over `Rat` each `/` and `⁻¹`) in the goal
    /// gets a sign fact (`a * a ≥ 0`; else from the parts' signs, which
    /// `linarith` proves from the hypotheses and the facts so far), then
    /// `linarith` proves the goal from the hypotheses and those facts.
    fn tac_positivity(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        self.enter(g);
        let gty = self.m.instantiate(&self.goal_ty(g));
        // Over `Nat`: `0 < e` structurally, `0 ≤ e` always.
        {
            let (h, args) = gty.unfold_apps();
            let nat = Expr::cnst("Nat".into(), vec![]);
            let rel = h.const_name().map(|n| n.to_string()).unwrap_or_default();
            if (rel == "LT.lt" || rel == "LE.le" || rel == "GT.gt" || rel == "GE.ge")
                && args.len() == 4
                && args[0] == nat
            {
                if self.st.env.get("Nat.pos_goal").is_none() {
                    return err(pos, "`positivity` over `Nat` needs `import Std.Arith`");
                }
                let e = if rel.starts_with('G') {
                    &args[2]
                } else {
                    &args[3]
                };
                if rel.ends_with("le") || rel == "GE.ge" {
                    return self.tac_omega(g, pos);
                }
                return match self.pos_nat(&e.clone(), pos, 8) {
                    Some(pf) => self.close(g, &pf, pos),
                    None => err(
                        pos,
                        format!("`positivity` failed to prove {}", self.m.show(&gty)),
                    ),
                };
            }
        }
        self.lin_setup(&gty, g, pos)?;
        let carrier = self.lin_ty;
        if self.st.env.get(&self.lin_name("mul_self_nonneg")).is_none() {
            return err(
                pos,
                if carrier == "LinOrdRing" {
                    "`positivity` needs `import Std.OrderedField`".to_string()
                } else {
                    format!("`positivity` needs `import Std.{carrier}`")
                },
            );
        }
        let mut prods = Vec::new();
        let rty = self.lin_rty.clone();
        collect_products(&gty, &rty, carrier == "Rat", &mut prods);
        let mut facts: Vec<(Expr, Expr)> = Vec::new();
        for p in prods {
            let (ph, _) = p.unfold_apps();
            let ph = ph.const_name().map(|n| n.to_string()).unwrap_or_default();
            if ph.ends_with("Div.div") || ph.ends_with("Div.hDiv") || ph == "Inv.inv" {
                let (_, args) = p.unfold_apps();
                let n = args.len();
                let lemmas: Vec<(&str, Vec<Expr>)> = if ph == "Inv.inv" {
                    vec![("Rat.pos_inv", vec![args[n - 1].clone()])]
                } else {
                    let (a, b) = (args[n - 2].clone(), args[n - 1].clone());
                    vec![
                        ("Rat.pos_div", vec![a.clone(), b.clone()]),
                        ("Rat.nonneg_div", vec![a, b]),
                    ]
                };
                for (lemma, xs) in lemmas {
                    let f = Expr::apps(Expr::cnst(lemma.into(), vec![]), xs);
                    let mut fty = self.infer(&f, pos)?;
                    let mut hyps = Vec::new();
                    let mut ok = true;
                    let mk = self.m.mark();
                    while let Kind::Pi(_, d, b) = self.whnf(&fty, pos)?.kind() {
                        let (d, b) = (d.clone(), b.clone());
                        match self.lin_prove(&d, &facts, pos) {
                            Ok(h) => {
                                fty = b.instantiate1(&h);
                                hyps.push(h);
                            }
                            Err(_) => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok {
                        facts.push((Expr::apps(f, hyps), fty));
                        break;
                    }
                    self.m.rollback(mk);
                }
                continue;
            }
            let (_, args) = p.unfold_apps();
            let n = args.len();
            let (a, b) = (args[n - 2].clone(), args[n - 1].clone());
            if a == b {
                let pf = self.lin_app("mul_self_nonneg", vec![a]);
                let ty = self.infer(&pf, pos)?;
                facts.push((pf, ty));
                continue;
            }
            for lemma in [
                "mul_pos",
                "mul_pos_of_neg_of_neg",
                "mul_nonneg",
                "mul_nonneg_of_nonpos_of_nonpos",
            ] {
                let f = self.lin_app(lemma, vec![a.clone(), b.clone()]);
                let fty = self.infer(&f, pos)?;
                let fty = self.whnf(&fty, pos)?;
                let Kind::Pi(_, p1, rest) = fty.kind() else {
                    continue;
                };
                let Kind::Pi(_, p2, concl) = rest.kind() else {
                    continue;
                };
                let (p1, p2, concl) = (p1.clone(), p2.clone(), concl.clone());
                let mk = self.m.mark();
                let r1 = self.lin_prove(&p1, &facts, pos);
                let Ok(h1) = r1 else {
                    self.m.rollback(mk);
                    continue;
                };
                let Ok(h2) = self.lin_prove(&p2, &facts, pos) else {
                    self.m.rollback(mk);
                    continue;
                };
                facts.push((Expr::apps(f, [h1, h2]), concl));
                break;
            }
        }
        match self.lin_prove(&gty, &facts, pos) {
            Ok(pf) => self.close(g, &pf, pos),
            Err(_) => err(
                pos,
                format!("`positivity` failed to prove {}", self.m.show(&gty)),
            ),
        }
    }

    /// `linarith`'s lemma `X` for the carrier: `Rat.X`, `Int.X`, or
    /// `LinOrdRing.X` (some under a primed name there).
    fn lin_name(&self, x: &str) -> String {
        if self.lin_ty == "LinOrdRing" {
            match x {
                "le_antisymm" | "mul_pos" | "mul_nonneg" => format!("LinOrdRing.{x}'"),
                _ => format!("LinOrdRing.{x}"),
            }
        } else if self.lin_ty == "Int" && x == "le_antisymm" {
            "Int.lin_le_antisymm".to_string()
        } else {
            format!("{}.{x}", self.lin_ty)
        }
    }

    /// The lemma `X` applied to the carrier's arguments, then `args`.
    fn lin_app(&self, x: &str, args: Vec<Expr>) -> Expr {
        let n = self.lin_name(x);
        self.lin_app_full(&n, args)
    }

    fn lin_app_full(&self, n: &str, args: Vec<Expr>) -> Expr {
        let all: Vec<Expr> = self.lin_pre.iter().cloned().chain(args).collect();
        self.mk_app_const(n, vec![], all)
    }

    /// The carrier for `linarith`: `Int`, a type with a `LinOrdRing`
    /// instance, else `Rat`.
    fn lin_setup(&mut self, gty: &Expr, g: &Goal, pos: Pos) -> EResult<()> {
        self.lin_ty = "Rat";
        self.lin_rty = Expr::cnst("Rat".into(), vec![]);
        self.lin_pre = Vec::new();
        self.lin_field = Vec::new();
        // The goal's carrier; for `False`, the hypotheses', latest first,
        // the first that `linarith` works over.
        for c in self.lin_carriers(gty, g) {
            if self.lin_setup_at(c, pos)? {
                return Ok(());
            }
        }
        Ok(())
    }

    /// `linarith` over `c`, if it can: `Int`, `Rat`, or a type with a
    /// `LinOrdRing` instance.
    fn lin_setup_at(&mut self, c: Expr, pos: Pos) -> EResult<bool> {
        match c.const_name().map(|n| &**n) {
            Some("Int") => {
                self.lin_ty = "Int";
                self.lin_rty = c;
                return Ok(true);
            }
            Some("Rat") => return Ok(true),
            _ => {}
        }
        if self.st.env.get("LinOrdRing").is_none() {
            return Ok(false);
        }
        let live = self.m.live.clone();
        let mut pre = vec![c.clone()];
        for class in ["Add", "Mul", "Neg", "Sub", "IntCast", "LE", "LT"] {
            let goal = Expr::app(Expr::cnst(class.into(), vec![Level::Zero]), c.clone());
            match self.synth(&goal, &live, 0, pos)? {
                Some(i) => pre.push(i),
                None => return Ok(false),
            }
        }
        let cr = Expr::apps(
            Expr::cnst("CommRing".into(), vec![Level::Zero]),
            pre[..6].iter().cloned(),
        );
        let Some(cri) = self.synth(&cr, &live, 0, pos)? else {
            return Ok(false);
        };
        pre.push(cri);
        let lo = Expr::apps(Expr::cnst("LinOrdRing".into(), vec![]), pre.iter().cloned());
        let Some(loi) = self.synth(&lo, &live, 0, pos)? else {
            return Ok(false);
        };
        pre.push(loi);
        // A field: `Inv`, `Div` and `OrderedField` (#34).
        let mut field = Vec::new();
        for class in ["Inv", "Div"] {
            let goal = Expr::app(Expr::cnst(class.into(), vec![Level::Zero]), c.clone());
            if let Some(i) = self.synth(&goal, &live, 0, pos)? {
                field.push(i);
            }
        }
        if field.len() == 2 && self.st.env.get("OrderedField.lin_div_mul").is_some() {
            let args: Vec<Expr> = pre[..8]
                .iter()
                .chain(field.iter())
                .chain(pre[8..10].iter())
                .cloned()
                .collect();
            let of = Expr::apps(Expr::cnst("OrderedField".into(), vec![]), args);
            match self.synth(&of, &live, 0, pos)? {
                Some(i) => field.push(i),
                None => field.clear(),
            }
        } else {
            field.clear();
        }
        self.lin_ty = "LinOrdRing";
        self.lin_rty = c;
        self.lin_pre = pre;
        self.lin_field = field;
        Ok(true)
    }

    /// The carrier type of a `<`, `≤`, `=` or `¬` goal; for `False`, of the
    /// first such hypothesis over a type other than `Nat`.
    fn lin_carrier_expr(&mut self, gty: &Expr, g: &Goal) -> Option<Expr> {
        fn of(e: &Expr) -> Option<Expr> {
            let (h, args) = e.unfold_apps();
            let ty = match (h.const_name().map(|n| &**n), args.len()) {
                (Some("LT.lt" | "LE.le"), 4) | (Some("Eq"), 3) => &args[0],
                (Some("Not"), 1) => return of(&args[0]),
                (Some("Int.le" | "Int.lt"), 2) => return Some(Expr::cnst("Int".into(), vec![])),
                _ => return None,
            };
            if ty.const_name().map(|n| &**n) == Some("Nat") || matches!(ty.kind(), Kind::Sort(_)) {
                return None;
            }
            Some(ty.clone())
        }
        if let Some(t) = of(gty) {
            return Some(t);
        }
        for id in g.live.clone().into_iter().rev() {
            let ty = self.m.instantiate(&self.m.locals[&id].ty.clone());
            if let Some(t) = of(&ty) {
                return Some(t);
            }
        }
        None
    }

    /// The candidate carriers: the goal's, else each hypothesis's (latest
    /// first), without repeats.
    fn lin_carriers(&mut self, gty: &Expr, g: &Goal) -> Vec<Expr> {
        let mut out: Vec<Expr> = Vec::new();
        if let Some(t) = self.lin_carrier_expr(gty, g) {
            if gty.const_name().map(|n| &**n) != Some("False") {
                return vec![t];
            }
        }
        let fls = Expr::cnst("False".into(), vec![]);
        for id in g.live.clone().into_iter().rev() {
            let ty = self.m.instantiate(&self.m.locals[&id].ty.clone());
            let one = Goal {
                live: vec![],
                ..g.clone()
            };
            if let Some(t) = self.lin_carrier_expr(&ty, &one).filter(|_| ty != fls) {
                if !out.contains(&t) {
                    out.push(t);
                }
            }
        }
        out
    }

    fn tac_linarith(&mut self, g: &Goal, extra: &[ast::Expr], pos: Pos) -> EResult<()> {
        self.enter(g);
        // Over `Int` when the goal (or, for `False`, a hypothesis) is.
        let gty0 = self.m.instantiate(&self.goal_ty(g));
        self.lin_setup(&gty0, g, pos)?;
        if self.st.env.get(&self.lin_name("lin_false_lt")).is_none() {
            return err(
                pos,
                match self.lin_ty {
                    "Int" => "`linarith` over `Int` needs `import Std.Int`",
                    "LinOrdRing" => {
                        "`linarith` over a `LinOrdRing` needs `import Std.OrderedField`"
                    }
                    _ => "`linarith` needs `import Std.Rat`",
                },
            );
        }
        let mut ext = Vec::new();
        for e in extra {
            let (v, _) = self.elab(e, None)?;
            self.synthesize(false)?;
            let v = self.m.instantiate(&v);
            let ty = self.infer(&v, pos)?;
            let ty = self.m.instantiate(&ty);
            ext.push((v, ty));
        }
        let gty = self.m.instantiate(&self.goal_ty(g));
        let pf = self.lin_prove_ne(&gty, &ext, 0, pos)?;
        self.close(g, &pf, pos)
    }

    /// `lin_prove`, and when it fails, case splits on hypotheses `a ≠ b`
    /// (from the `skip`-th on, at most four): `a < b` or `b < a`.
    fn lin_prove_ne(
        &mut self,
        gty: &Expr,
        ext: &[(Expr, Expr)],
        skip: usize,
        pos: Pos,
    ) -> EResult<Expr> {
        let mk = self.m.mark();
        let first = match self.lin_prove(gty, ext, pos) {
            Ok(p) => return Ok(p),
            Err(e) => e,
        };
        self.m.rollback(mk);
        let lemma = self.lin_name("lt_or_gt_of_ne");
        if skip >= 4 || self.st.env.get(&lemma).is_none() {
            return Err(first);
        }
        let mut cands: Vec<(Expr, Expr)> = Vec::new();
        for id in self.m.live.clone() {
            let ty = self.m.instantiate(&self.m.locals[&id].ty.clone());
            cands.push((Expr::fvar(id), ty));
        }
        cands.extend(ext.iter().cloned());
        // `a ≠ b` over the carrier: (proof, a, b).
        let mut nes: Vec<(Expr, Expr, Expr)> = Vec::new();
        for (p, ty) in cands {
            let ty = beta_deep(&self.m.instantiate(&ty));
            let (h, args) = ty.unfold_apps();
            let eq = match (h.const_name().map(|n| &**n), args.len()) {
                (Some("Ne"), 3) => Some(args.clone()),
                (Some("Not"), 1) => {
                    let (h2, a2) = args[0].unfold_apps();
                    (h2.const_name().map(|n| &**n) == Some("Eq") && a2.len() == 3).then_some(a2)
                }
                _ => None,
            };
            if let Some(a) = eq {
                if a[0] == self.lin_rty {
                    nes.push((p, a[1].clone(), a[2].clone()));
                }
            }
        }
        let Some((p, a, b)) = nes.get(skip).cloned() else {
            return Err(first);
        };
        let or_pf = self.lin_app_full(&lemma, vec![a.clone(), b.clone(), p]);
        let or_ty = self.infer(&or_pf, pos)?;
        let or_ty = self.m.instantiate(&or_ty);
        let (_, oa) = or_ty.unfold_apps();
        if oa.len() != 2 {
            return Err(first);
        }
        let (lt_ab, lt_ba) = (oa[0].clone(), oa[1].clone());
        let branch = |s: &mut Self, hty: &Expr| -> EResult<Expr> {
            let x =
                s.m.push_local("h✝ne", hty.clone(), None, BinderInfo::Default);
            let mut ext2 = ext.to_vec();
            ext2.push((x.clone(), hty.clone()));
            let r = s.lin_prove_ne(gty, &ext2, skip + 1, pos);
            let r = r.map(|pf| s.m.mk_lam(std::slice::from_ref(&x), pf));
            s.m.pop_locals(1);
            r
        };
        let (l, r) = match (branch(self, &lt_ab), branch(self, &lt_ba)) {
            (Ok(l), Ok(r)) => (l, r),
            _ => return Err(first),
        };
        Ok(self.mk_app_const(
            "Or.elim",
            vec![],
            vec![lt_ab, lt_ba, gty.clone(), or_pf, l, r],
        ))
    }

    /// `0 < e` to `0 ≤ e`.
    fn lin_weaken(&mut self, pf: Expr, pos: Pos) -> EResult<Expr> {
        let t = self.infer(&pf, pos)?;
        let t = self.m.instantiate(&t);
        let (_, ta) = t.unfold_apps();
        Ok(self.lin_app("le_of_lt", vec![ta[2].clone(), ta[3].clone(), pf]))
    }

    /// The domain of the first argument the partial application `f` still
    /// takes.
    fn lin_dom(&mut self, f: &Expr, pos: Pos) -> EResult<Expr> {
        let ty = self.infer(f, pos)?;
        let ty = self.whnf(&ty, pos)?;
        match ty.kind() {
            Kind::Pi(_, d, _) => Ok(self.m.instantiate(d)),
            _ => err(pos, "`linarith`: internal error (lemma shape)"),
        }
    }

    /// `Int.le a b` and `Int.lt a b` (what `Int.le_total` and unfolded
    /// lemmas give) as `a ≤ b` and `a < b`, also under `¬`; they are the
    /// same by definition.
    fn lin_norm_rel(&mut self, ty: &Expr, pos: Pos) -> Expr {
        let (h, args) = ty.unfold_apps();
        let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
        match (name.as_str(), args.len()) {
            ("Not", 1) => {
                let inner = self.lin_norm_rel(&args[0], pos);
                self.mk_app_const("Not", vec![], vec![inner])
            }
            ("Int.le" | "Int.lt", 2) => {
                let class = if name == "Int.le" { "LE" } else { "LT" };
                let int = Expr::cnst("Int".into(), vec![]);
                let goal = Expr::app(Expr::cnst(class.into(), vec![Level::Zero]), int.clone());
                let live = self.m.live.clone();
                match self.synth(&goal, &live, 0, pos) {
                    Ok(Some(inst)) => self.mk_app_const(
                        &format!("{class}.{}", if class == "LE" { "le" } else { "lt" }),
                        vec![Level::Zero],
                        vec![int, inst, args[0].clone(), args[1].clone()],
                    ),
                    _ => ty.clone(),
                }
            }
            _ => ty.clone(),
        }
    }

    fn lin_prove(&mut self, gty: &Expr, ext: &[(Expr, Expr)], pos: Pos) -> EResult<Expr> {
        let gty = beta_deep(&self.m.instantiate(gty));
        let gty = &self.lin_norm_rel(&gty, pos);
        let (h, args) = gty.unfold_apps();
        let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
        let rty = self.lin_rty.clone();
        let rat = |x: &Expr| *x == rty;
        let under = |s: &mut Self, hty: Expr, ext: &[(Expr, Expr)]| -> EResult<Expr> {
            let x =
                s.m.push_local("h✝linarith", hty.clone(), None, BinderInfo::Default);
            let mut ext2 = ext.to_vec();
            ext2.push((x.clone(), hty));
            let r = s.lin_refute(&ext2, pos);
            let r = r.map(|pf| s.m.mk_lam(std::slice::from_ref(&x), pf));
            s.m.pop_locals(1);
            r
        };
        match (name.as_str(), args.len()) {
            ("False", 0) => self.lin_refute(ext, pos),
            ("LT.lt" | "LE.le", 4) if rat(&args[0]) => {
                let lemma = if name == "LT.lt" {
                    &self.lin_name("lin_goal_lt")
                } else {
                    &self.lin_name("lin_goal_le")
                };
                let f = self.lin_app_full(lemma, vec![args[2].clone(), args[3].clone()]);
                // `b ≤ a → False` (or `b < a → False`): its domain.
                let arrow = self.lin_dom(&f, pos)?;
                let Kind::Pi(_, hty, _) = arrow.kind() else {
                    return err(pos, "`linarith`: internal error (goal shape)");
                };
                let lam = under(self, hty.clone(), ext)?;
                Ok(Expr::app(f, lam))
            }
            ("Eq", 3) if rat(&args[0]) => {
                let f = self.lin_app("le_antisymm", vec![args[1].clone(), args[2].clone()]);
                let le1 = self.lin_dom(&f, pos)?;
                let h1 = self.lin_prove(&le1, ext, pos)?;
                let f = Expr::app(f, h1);
                let le2 = self.lin_dom(&f, pos)?;
                let h2 = self.lin_prove(&le2, ext, pos)?;
                Ok(Expr::app(f, h2))
            }
            ("Not", 1) => under(self, args[0].clone(), ext),
            _ => err(
                pos,
                format!(
                    "`linarith`: the goal is not `<`, `≤`, `=`, `¬` or `False` over `{}`: {}{}",
                    if self.lin_ty == "LinOrdRing" {
                        self.show(&self.lin_rty.clone())
                    } else {
                        self.lin_ty.to_string()
                    },
                    self.show(gty),
                    if self.lin_ty == "Rat" {
                        " (over another type, `linarith` needs a `LinOrdRing` instance for it: `import Std.OrderedField`)"
                    } else {
                        ""
                    }
                ),
            ),
        }
    }

    /// A proof of `False` from the linear facts in context and `ext`.
    /// For an atom `t / k` over a field, with `k` a positive constant:
    /// `0 ≤ t / k * k - t` and `0 ≤ t - t / k * k` (from `t / k * k = t`,
    /// `0 < k` by `linarith` itself). Empty for any other atom.
    /// `lhs`, `rhs`, `heq` with each `Decidable` instance argument of an
    /// `ite`, `dite` or `decide` in `lhs` replaced by a fresh hole of its
    /// type (the rule is generic in it). `None`: there is none.
    fn generalize_decidable(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        heq: &Expr,
        pos: Pos,
    ) -> Option<(Expr, Expr, Expr)> {
        fn collect(e: &Expr, out: &mut Vec<Expr>) {
            let (h, args) = e.unfold_apps();
            let idx = match (h.const_name().map(|n| &**n), args.len()) {
                (Some("ite" | "dite"), n) if n >= 3 => Some(2),
                (Some("Decidable.decide"), n) if n >= 2 => Some(1),
                _ => None,
            };
            if let Some(i) = idx {
                if !matches!(args[i].head().kind(), Kind::MVar(_)) && !out.contains(&args[i]) {
                    out.push(args[i].clone());
                }
            }
            match e.kind() {
                Kind::App(f, a) => {
                    collect(f, out);
                    collect(a, out);
                }
                Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => {
                    collect(t, out);
                    collect(b, out);
                }
                _ => {}
            }
        }
        let (mut l, mut r, mut h) = (
            self.m.instantiate(lhs),
            self.m.instantiate(rhs),
            self.m.instantiate(heq),
        );
        let mut ds = Vec::new();
        collect(&l, &mut ds);
        if ds.is_empty() {
            return None;
        }
        for d in ds {
            if d.bvar_range() > 0 {
                continue;
            }
            let Ok(ty) = self.infer(&d, pos) else {
                continue;
            };
            let ty = self.m.instantiate(&ty);
            let hole = self.m.new_mvar(ty, MOrigin::Natural);
            l = replace_expr(&l, &d, &hole);
            r = replace_expr(&r, &d, &hole);
            h = replace_expr(&h, &d, &hole);
        }
        Some((l, r, h))
    }

    /// Two `linarith` atoms are one: up to syntax and numerals, bound
    /// variable names (leemath #42), inherited accessors (`D.inv` as
    /// `C.inv`), and instance arguments up to defeq (#43).
    fn lin_atom_same(&mut self, a: &Expr, b: &Expr, pos: Pos) -> bool {
        if a == b || lit_norm(a) == lit_norm(b) {
            return true;
        }
        let a2 = erase_binder_names(&beta_deep(&unfold_inherited(self.st, a)));
        let b2 = erase_binder_names(&beta_deep(&unfold_inherited(self.st, b)));
        if a2 == b2 {
            return true;
        }
        let (ha, xa) = a2.unfold_apps();
        let (hb, xb) = b2.unfold_apps();
        let Kind::Const(n, _) = ha.kind() else {
            return false;
        };
        if ha != hb || xa.len() != xb.len() {
            return false;
        }
        let mut infos = Vec::new();
        if let Some(d) = self.st.env.get(n) {
            let mut t = d.ty.clone();
            while let Kind::Pi(bi, _, body) = t.kind() {
                infos.push(bi.info);
                t = body.clone();
            }
        }
        let mk = self.m.mark();
        for (i, (x, y)) in xa.iter().zip(xb.iter()).enumerate() {
            if x == y {
                continue;
            }
            let inst = infos.get(i) == Some(&BinderInfo::Instance);
            if !inst || !matches!(self.defeq(x, y, pos), Ok(true)) {
                self.m.rollback(mk);
                return false;
            }
        }
        true
    }

    fn lin_div_facts(&mut self, a: &Expr, pos: Pos) -> EResult<Vec<Expr>> {
        let rty = self.lin_rty.clone();
        let Some((t, k)) = fs_is_div(a, &rty) else {
            return Ok(vec![]);
        };
        // `k` a constant (no atoms) with a positive value.
        let mut tmp: Vec<Expr> = Vec::new();
        let tk = {
            let mut same = |x: &Expr, y: &Expr| x == y;
            comm_ring_reify(&k, &rty, &[], &mut tmp, &mut same)
        };
        if !tmp.is_empty() {
            return Ok(vec![]);
        }
        let Some(poly) = iterm_poly(&tk) else {
            return Ok(vec![]);
        };
        let kv: i128 = poly
            .iter()
            .filter(|(m, _)| m.is_empty())
            .map(|(_, v)| *v)
            .sum();
        if kv <= 0 || poly.iter().any(|(m, v)| !m.is_empty() && *v != 0) {
            return Ok(vec![]);
        }
        let pre = self.lin_pre.clone();
        let fl = self.lin_field.clone();
        let args: Vec<Expr> = pre[..8]
            .iter()
            .chain(fl[..2].iter())
            .chain(pre[8..10].iter())
            .chain(std::iter::once(&fl[2]))
            .cloned()
            .chain([t, k])
            .collect();
        let f = self.mk_app_const("OrderedField.lin_div_mul", vec![], args);
        let fty = self.infer(&f, pos)?;
        let fty = self.m.instantiate(&fty);
        let Kind::Pi(_, dom, _) = fty.kind() else {
            return Ok(vec![]);
        };
        let dom = dom.clone();
        let mk = self.m.mark();
        self.lin_in_div = true;
        let hk = self.lin_prove(&dom, &[], pos);
        self.lin_in_div = false;
        let hk = match hk {
            Ok(h) => h,
            Err(_) => {
                self.m.rollback(mk);
                return Ok(vec![]);
            }
        };
        let pf = Expr::app(f, hk);
        let ty = self.infer(&pf, pos)?;
        let ty = self.m.instantiate(&ty);
        let (_, ea) = ty.unfold_apps();
        if ea.len() != 3 {
            return Ok(vec![]);
        }
        Ok(["lin_eq", "lin_eq'"]
            .iter()
            .map(|l| self.lin_app(l, vec![ea[1].clone(), ea[2].clone(), pf.clone()]))
            .collect())
    }

    /// The carrier's own `0` and `1` in `e` (`Zero.zero`, `One.one`) that
    /// `linarith` must keep as atoms: over a `LinOrdRing` those that are not
    /// the cast numeral by definition (as `ring`, leemath #34); over `Int`
    /// and `Rat`, all of them.
    fn lin_opaque_nums(&mut self, e: &Expr, pos: Pos) -> Vec<Expr> {
        let rty = self.lin_rty.clone();
        if self.lin_ty == "LinOrdRing" && self.lin_pre.len() > 5 {
            let ic = self.lin_pre[5].clone();
            return self
                .ring_opaque_nums(&rty, &ic, &Level::Zero, &[e], pos)
                .into_iter()
                .filter(|x| {
                    matches!(
                        x.unfold_apps().0.const_name().map(|n| &**n),
                        Some("Zero.zero" | "One.one")
                    )
                })
                .collect();
        }
        fn walk(e: &Expr, rty: &Expr, out: &mut Vec<Expr>) {
            let (h, args) = e.unfold_apps();
            if matches!(h.const_name().map(|n| &**n), Some("Zero.zero" | "One.one"))
                && args.len() == 2
                && &args[0] == rty
            {
                if !out.contains(e) {
                    out.push(e.clone());
                }
                return;
            }
            for a in &args {
                walk(a, rty, out);
            }
        }
        let mut out = Vec::new();
        walk(e, &rty, &mut out);
        out
    }

    /// A proof of `((k : Int) : F) = x` from the first of `lemmas` whose
    /// right side unifies with `x` (its instance arguments synthesized).
    fn lin_cast_fact(&mut self, x: &Expr, lemmas: &[String], pos: Pos) -> EResult<Option<Expr>> {
        let live = self.m.live.clone();
        let rty = self.lin_rty.clone();
        for name in lemmas {
            let mk = self.m.mark();
            let Ok((mut t, mut ty)) = self.const_term(&name.as_str().into(), None, pos) else {
                self.m.rollback(mk);
                continue;
            };
            let mut subgoals = Vec::new();
            while let Kind::Pi(b, d, body) = ty.kind() {
                let h = self.m.new_mvar(d.clone(), crate::meta::MOrigin::Natural);
                if b.info == BinderInfo::Instance {
                    subgoals.push((h.clone(), d.clone()));
                }
                t = Expr::app(t, h.clone());
                ty = body.instantiate1(&h);
            }
            let (h, args) = ty.unfold_apps();
            let mut ok = h.const_name().map(|n| &**n) == Some("Eq")
                && args.len() == 3
                && matches!(self.defeq(&args[0], &rty, pos), Ok(true))
                && matches!(self.defeq(&args[2], x, pos), Ok(true));
            if ok {
                for (h, d) in subgoals {
                    let d = self.m.instantiate(&d);
                    let h = self.m.instantiate(&h);
                    if self.m.first_unassigned(&h).is_none() {
                        continue;
                    }
                    match self.synth(&d, &live, 0, pos)? {
                        Some(v) if matches!(self.defeq(&h, &v, pos), Ok(true)) => {}
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
            }
            let t = self.m.instantiate(&t);
            if ok && self.m.first_unassigned(&t).is_none() {
                return Ok(Some(t));
            }
            self.m.rollback(mk);
        }
        Ok(None)
    }

    fn lin_refute(&mut self, ext: &[(Expr, Expr)], pos: Pos) -> EResult<Expr> {
        let rat = self.lin_rty.clone();
        let is_rat = |x: &Expr| *x == rat;
        let mut cands: Vec<(Expr, Expr)> = Vec::new();
        for id in self.m.live.clone() {
            let ty = self.m.instantiate(&self.m.locals[&id].ty.clone());
            cands.push((Expr::fvar(id), ty));
        }
        cands.extend(ext.iter().cloned());
        // Facts `0 ≤ e` / `0 < e`: (proof, e, strict).
        let mut facts: Vec<(Expr, Expr, bool)> = Vec::new();
        cands.reverse();
        while let Some((p, ty)) = cands.pop() {
            let ty = beta_deep(&self.m.instantiate(&ty));
            let ty = self.lin_norm_rel(&ty, pos);
            let (h, args) = ty.unfold_apps();
            let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
            let mut proofs: Vec<(Expr, bool)> = Vec::new();
            match (name.as_str(), args.len()) {
                ("And", 2) => {
                    let l = self.mk_app_const(
                        "And.left",
                        vec![],
                        vec![args[0].clone(), args[1].clone(), p.clone()],
                    );
                    let r = self.mk_app_const(
                        "And.right",
                        vec![],
                        vec![args[0].clone(), args[1].clone(), p],
                    );
                    cands.push((l, args[0].clone()));
                    cands.push((r, args[1].clone()));
                }
                ("LE.le", 4) if is_rat(&args[0]) => proofs.push((
                    self.lin_app("lin_le", vec![args[2].clone(), args[3].clone(), p]),
                    false,
                )),
                ("LT.lt", 4) if is_rat(&args[0]) => proofs.push((
                    self.lin_app("lin_lt", vec![args[2].clone(), args[3].clone(), p]),
                    true,
                )),
                ("Eq", 3) if is_rat(&args[0]) => {
                    for l in ["lin_eq", "lin_eq'"] {
                        proofs.push((
                            self.lin_app(l, vec![args[1].clone(), args[2].clone(), p.clone()]),
                            false,
                        ));
                    }
                }
                ("Not", 1) => {
                    let (h2, a2) = args[0].unfold_apps();
                    let n2 = h2.const_name().map(|n| n.to_string()).unwrap_or_default();
                    match (n2.as_str(), a2.len()) {
                        ("LT.lt", 4) if is_rat(&a2[0]) => proofs.push((
                            self.lin_app("lin_not_lt", vec![a2[2].clone(), a2[3].clone(), p]),
                            false,
                        )),
                        ("LE.le", 4) if is_rat(&a2[0]) => proofs.push((
                            self.lin_app("lin_not_le", vec![a2[2].clone(), a2[3].clone(), p]),
                            true,
                        )),
                        _ => {}
                    }
                }
                _ => {}
            }
            for (pf, strict) in proofs {
                let t = self.infer(&pf, pos)?;
                let t = self.m.instantiate(&t);
                let (_, ta) = t.unfold_apps();
                if ta.len() == 4 {
                    if strict && self.lin_ty == "Int" {
                        // `0 < e` over `Int` is `0 ≤ e - 1`.
                        let pf2 =
                            self.mk_app_const("Int.lin_strict", vec![], vec![ta[3].clone(), pf]);
                        let side = self.lin_side(&pf2, pos)?;
                        facts.push((pf2, side, false));
                    } else {
                        facts.push((pf, ta[3].clone(), strict));
                    }
                }
            }
        }
        // `nlinarith`: products of pairs of facts (squares included).
        if self.lin_nl {
            // Squares in the facts (the negated goal among them): `0 ≤ a * a`.
            if self.st.env.get(&self.lin_name("mul_self_nonneg")).is_some() {
                let mut prods = Vec::new();
                let rty = self.lin_rty.clone();
                for (_, e, _) in &facts {
                    let e = self.m.instantiate(e);
                    collect_products(&e, &rty, false, &mut prods);
                }
                for p in prods {
                    let (_, args) = p.unfold_apps();
                    let n = args.len();
                    if n >= 2 && args[n - 2] == args[n - 1] {
                        let pf = self.lin_app("mul_self_nonneg", vec![args[n - 1].clone()]);
                        let side = self.lin_side(&pf, pos)?;
                        facts.push((pf, side, false));
                    }
                }
            }
            let base: Vec<(Expr, Expr, bool)> = facts.iter().take(8).cloned().collect();
            for i in 0..base.len() {
                for j in i..base.len() {
                    let (pi, ei, si) = base[i].clone();
                    let (pj, ej, sj) = base[j].clone();
                    let pf = if si && sj {
                        self.lin_app("mul_pos", vec![ei, ej, pi, pj])
                    } else {
                        let pi = if si { self.lin_weaken(pi, pos)? } else { pi };
                        let pj = if sj { self.lin_weaken(pj, pos)? } else { pj };
                        self.lin_app("mul_nonneg", vec![ei, ej, pi, pj])
                    };
                    let side = self.lin_side(&pf, pos)?;
                    facts.push((pf, side, si && sj));
                }
            }
        }
        // Linear forms over monomials (products of atoms).
        let mut atoms: Vec<Expr> = Vec::new();
        let mut polys = Vec::new();
        let mut i = 0;
        let mut divs_seen = 0;
        let mut casts_seen: Vec<Expr> = Vec::new();
        let mut cast_lemmas: Option<Vec<String>> = None;
        while i < facts.len() {
            let e = self.zeta_locals(&self.m.instantiate(&facts[i].1));
            let opaque = self.lin_opaque_nums(&e, pos);
            // Such a `One.one`: `((1 : Int) : F) = One.one` from a cast lemma
            // (`intCast_one`), as an equation (leemath #34).
            for x in &opaque {
                if casts_seen.contains(x) {
                    continue;
                }
                casts_seen.push(x.clone());
                let lemmas = match &cast_lemmas {
                    Some(l) => l.clone(),
                    None => {
                        let l = self.ring_cast_lemmas();
                        cast_lemmas = Some(l.clone());
                        l
                    }
                };
                if let Some(pf) = self.lin_cast_fact(x, &lemmas, pos)? {
                    let ty = self.infer(&pf, pos)?;
                    let ty = self.m.instantiate(&ty);
                    let (_, ea) = ty.unfold_apps();
                    if ea.len() == 3 {
                        // The right side as `x` itself (the lemma's own
                        // `1` is defeq to it, but would read as `1`).
                        for l in ["lin_eq", "lin_eq'"] {
                            let p2 = self.lin_app(l, vec![ea[1].clone(), x.clone(), pf.clone()]);
                            let side = self.lin_side(&p2, pos)?;
                            facts.push((p2, side, false));
                        }
                    }
                }
            }
            let t = {
                // Atoms up to syntax (Lean: reducible defeq), which is cheap.
                let mut same = |a: &Expr, b: &Expr| self.lin_atom_same(a, b, pos);
                comm_ring_reify(&e, &rat, &opaque, &mut atoms, &mut same)
            };
            polys.push(iterm_poly(&t));
            i += 1;
            // Over a field: an atom `t / k` with `k` a positive constant
            // (`1 + 1`): the fact `t / k * k = t` (leemath #34).
            while self.lin_ty == "LinOrdRing"
                && self.lin_field.len() == 3
                && !self.lin_in_div
                && divs_seen < atoms.len()
            {
                let a = atoms[divs_seen].clone();
                divs_seen += 1;
                for p2 in self.lin_div_facts(&a, pos)? {
                    let side = self.lin_side(&p2, pos)?;
                    facts.push((p2, side, false));
                }
            }
            // An atom `t / k` (numeral `k > 0`): the fact `t / k * k = t`.
            while self.lin_ty == "Rat" && divs_seen < atoms.len() {
                let a = atoms[divs_seen].clone();
                divs_seen += 1;
                let (h, args) = a.unfold_apps();
                if h.const_name().map(|n| &**n) != Some("Div.div") || args.len() != 4 {
                    continue;
                }
                let (kh, kargs) = args[3].unfold_apps();
                let k = match (kh.const_name().map(|n| &**n), kargs.len()) {
                    (Some("OfNat.ofNat"), 3) => nat_lit(&kargs[1]),
                    _ => None,
                };
                let Some(k) = k.filter(|k| *k > 0) else {
                    continue;
                };
                let hk = self.mk_app_const(
                    "Nat.succ_pos",
                    vec![],
                    vec![Expr::nat(lee_core::bignum::BigNat::from_u64(k - 1))],
                );
                let klit = Expr::nat(lee_core::bignum::BigNat::from_u64(k));
                let pf = self.lin_app("div_lit_mul", vec![args[2].clone(), klit, hk]);
                let ty = self.infer(&pf, pos)?;
                let ty = self.m.instantiate(&ty);
                let (_, ea) = ty.unfold_apps();
                for l in ["lin_eq", "lin_eq'"] {
                    let p2 = self.lin_app(l, vec![ea[1].clone(), ea[2].clone(), pf.clone()]);
                    let side = self.lin_side(&p2, pos)?;
                    facts.push((p2, side, false));
                }
            }
        }
        let mut rows: Vec<LinRow> = Vec::new();
        let n = facts.len();
        for (i, (_, _, strict)) in facts.iter().enumerate() {
            let Some(poly) = polys[i].clone() else {
                continue;
            };
            let mut row = LinRow {
                c: std::collections::BTreeMap::new(),
                k: 0,
                strict: *strict,
                combo: vec![0; n],
            };
            for (m, v) in poly {
                if m.is_empty() {
                    row.k = v;
                } else if v != 0 {
                    row.c.insert(m, v);
                }
            }
            row.combo[i] = 1;
            rows.push(row);
        }
        // Fourier–Motzkin can blow up with many facts (a long proof's
        // context) and give up: then the latest facts alone, which are
        // usually the ones that matter, in growing sets.
        let mut found = lin_fm(rows.clone());
        let mut k = 4;
        while found.is_none() && k < rows.len() {
            found = lin_fm(rows[rows.len() - k..].to_vec());
            k *= 2;
        }
        let Some(found) = found else {
            let carrier = self.show(&self.lin_rty.clone());
            return err(
                pos,
                format!("`linarith`: no contradiction from the linear facts (over `{carrier}`; products of variables are atoms, `/` and `⁻¹` too)"),
            );
        };
        // Σ mᵢ·eᵢ, with its proof of `0 ≤ _` or `0 < _`.
        let mut acc: Option<(Expr, bool)> = None;
        for (i, m) in found.combo.iter().enumerate() {
            if *m == 0 {
                continue;
            }
            let (pf, e, strict) = facts[i].clone();
            let lit = Expr::nat(lee_core::bignum::BigNat::from_u64(*m as u64));
            let s = if strict {
                let hk = self.mk_app_const(
                    "Nat.succ_pos",
                    vec![],
                    vec![Expr::nat(lee_core::bignum::BigNat::from_u64(*m as u64 - 1))],
                );
                self.lin_app("lin_scale_lt", vec![lit, hk, e, pf])
            } else {
                self.lin_app("lin_scale_le", vec![lit, e, pf])
            };
            acc = Some(match acc {
                None => (s, strict),
                Some((a, sa)) => {
                    let xa = self.lin_side(&a, pos)?;
                    let xs = self.lin_side(&s, pos)?;
                    let l = match (sa, strict) {
                        (false, false) => &self.lin_name("lin_add_le_le"),
                        (true, false) => &self.lin_name("lin_add_lt_le"),
                        (false, true) => &self.lin_name("lin_add_le_lt"),
                        (true, true) => &self.lin_name("lin_add_lt_lt"),
                    };
                    (self.lin_app_full(l, vec![xa, xs, a, s]), sa || strict)
                }
            });
        }
        let Some((acc, strict)) = acc else {
            return err(pos, "`linarith`: internal error (empty certificate)");
        };
        let x = self.lin_side(&acc, pos)?;
        let k = (-found.k) as u64;
        let klit = Expr::nat(lee_core::bignum::BigNat::from_u64(k));
        let partial = if strict {
            self.lin_app("lin_false_lt", vec![x, klit, acc])
        } else {
            let hk = self.mk_app_const(
                "Nat.succ_pos",
                vec![],
                vec![Expr::nat(lee_core::bignum::BigNat::from_u64(k - 1))],
            );
            self.lin_app("lin_false_le", vec![x, klit, hk, acc])
        };
        let eqty = self.lin_dom(&partial, pos)?;
        let eg = self.new_goal(eqty.clone());
        let (_, ea) = eqty.unfold_apps();
        let checked = if self.lin_ty == "Int" {
            Some(self.tac_ring_int(&eg, &ea[1], &ea[2], pos))
        } else {
            self.tac_ring_comm(&eg, &rat, &ea[1], &ea[2], pos)?
        };
        match checked {
            Some(Ok(())) => {}
            _ => {
                return err(
                    pos,
                    "`linarith`: internal error (`ring` did not check the certificate)",
                )
            }
        }
        let e = self.m.instantiate(&eg.hole);
        Ok(Expr::app(partial, e))
    }

    /// `e` with the `let`-bound locals replaced by their values.
    fn zeta_locals(&self, e: &Expr) -> Expr {
        if !e.has_fvar() {
            return e.clone();
        }
        match e.kind() {
            Kind::FVar(id) => match self.m.locals.get(id).and_then(|d| d.val.clone()) {
                Some(v) => self.zeta_locals(&self.m.instantiate(&v)),
                None => e.clone(),
            },
            Kind::App(f, a) => Expr::app(self.zeta_locals(f), self.zeta_locals(a)),
            Kind::Lam(b, d, body) => {
                Expr::lam(b.clone(), self.zeta_locals(d), self.zeta_locals(body))
            }
            Kind::Pi(b, d, body) => {
                Expr::pi(b.clone(), self.zeta_locals(d), self.zeta_locals(body))
            }
            Kind::Let(n, t, v, body) => Expr::let_(
                n.clone(),
                self.zeta_locals(t),
                self.zeta_locals(v),
                self.zeta_locals(body),
            ),
            _ => e.clone(),
        }
    }

    /// `e` from a proof of `0 ≤ e` or `0 < e`.
    fn lin_side(&mut self, pf: &Expr, pos: Pos) -> EResult<Expr> {
        let t = self.infer(pf, pos)?;
        let t = self.m.instantiate(&t);
        let (_, a) = t.unfold_apps();
        match a.get(3) {
            Some(e) => Ok(e.clone()),
            None => err(pos, "`linarith`: internal error (fact shape)"),
        }
    }

    /// `omega`, and if that fails, again in each case of a hypothesis
    /// `a ∨ b` (as Lean's `omega` does).
    /// `omega`: first over the `Nat` facts alone, as before v2.14, then,
    /// if that fails and the context has `Int` facts, with them too (so
    /// unrelated `Int` hypotheses never get in the way of a `Nat` proof).
    fn tac_omega(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        if self.omega_phase != 0 {
            return self.tac_omega_core(g, pos);
        }
        let has_int = self.st.env.get("Int.omega_le").is_some() && {
            self.enter(g);
            let gty = self.goal_ty(g);
            let goal_int = self.omega_int_goal_on(&gty);
            goal_int || !self.omega_int_atoms(g).is_empty()
        };
        let mk = self.m.mark();
        let first = if has_int && !self.omega_int_goal_on(&self.goal_ty(g)) {
            self.omega_phase = 1;
            let r = self.tac_omega_core(g, pos);
            self.omega_phase = 0;
            match r {
                Ok(()) => return Ok(()),
                Err(e) => Some(e),
            }
        } else {
            None
        };
        if !has_int {
            self.omega_phase = 1;
            let r = self.tac_omega_core(g, pos);
            self.omega_phase = 0;
            return r;
        }
        self.m.rollback(mk);
        self.enter(g);
        self.omega_phase = 2;
        let r = self.tac_omega_core(g, pos);
        self.omega_phase = 0;
        match (r, first) {
            (Ok(()), _) => Ok(()),
            (Err(_), Some(e)) => {
                self.m.rollback(mk);
                Err(e)
            }
            (Err(e), None) => Err(e),
        }
    }

    /// Whether the goal is an `Int` relation (`omega` then needs the
    /// `Int` facts from the start).
    fn omega_int_goal_on(&self, ty: &Expr) -> bool {
        let (h, args) = ty.unfold_apps();
        match (h.const_name().map(|n| &**n), args.len()) {
            (Some("LE.le" | "LT.lt"), 4) => self.is_int_ty(&args[0]),
            (Some("Eq" | "Ne"), 3) => self.is_int_ty(&args[0]),
            (Some("Not"), 1) => self.omega_int_goal_on(&args[0]),
            _ => false,
        }
    }

    fn tac_omega_core(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        let mk = self.m.mark();
        // An `Int` equation: both inequalities (`Int.le_antisymm`).
        if self.omega_int_on() {
            self.enter(g);
            let gty = self.goal_ty(g);
            let (h, args) = gty.unfold_apps();
            if h.const_name().map(|n| &**n) == Some("Eq")
                && args.len() == 3
                && self.is_int_ty(&args[0])
            {
                let (a, b) = (args[1].clone(), args[2].clone());
                let t1 = self.int_rel("LE.le", &a, &b);
                let t2 = self.int_rel("LE.le", &b, &a);
                let g1 = self.new_goal(t1);
                let g2 = self.new_goal(t2);
                let r = self
                    .tac_omega(&g1, pos)
                    .and_then(|_| self.tac_omega(&g2, pos));
                self.enter(g);
                if r.is_ok() {
                    let pf = self.mk_app_const(
                        "Int.le_antisymm",
                        vec![],
                        vec![a, b, g1.hole.clone(), g2.hole.clone()],
                    );
                    let pf = self.m.instantiate(&pf);
                    return self.close(g, &pf, pos);
                }
                return r;
            }
        }
        let e = match self.tac_omega_plain(g, pos) {
            Ok(()) => return Ok(()),
            Err(e) => e,
        };
        self.m.rollback(mk);
        if self.omega_split.len() >= 6 {
            return Err(e);
        }
        self.enter(g);
        let gty = self.goal_ty(g);
        // Over `Int`, the parts of an atom are unbounded together: split on
        // which part is zero (`Int.omega_sign`), so branch and bound sees
        // the bounds of the integer itself.
        if !self.omega_signs && self.omega_int_on() && self.st.env.get("Int.omega_sign").is_some() {
            let atoms = self.omega_int_atoms(g);
            if !atoms.is_empty() && atoms.len() <= 4 {
                self.omega_signs = true;
                let nat = Expr::cnst("Nat".into(), vec![]);
                let zero = Expr::nat(lee_core::bignum::BigNat::from_u64(0));
                let mut ty = gty.clone();
                for a in atoms.iter().rev() {
                    let side = |f: &str| {
                        Expr::apps(
                            Expr::cnst("Eq".into(), vec![Level::succ(Level::Zero)]),
                            [
                                nat.clone(),
                                Expr::app(Expr::cnst(f.into(), vec![]), a.clone()),
                                zero.clone(),
                            ],
                        )
                    };
                    let or = self.mk_app_const(
                        "Or",
                        vec![],
                        vec![side("Int.posPart"), side("Int.negPart")],
                    );
                    ty = Expr::pi(lee_core::expr::Binder::new("hs"), or, ty);
                }
                let pg = self.new_goal(ty);
                let r = (|| {
                    let mut cur = pg.clone();
                    for _ in &atoms {
                        cur = self.intro1(&cur, None, pos)?;
                    }
                    self.tac_omega(&cur, pos)
                })();
                self.omega_signs = false;
                self.enter(g);
                if r.is_ok() {
                    let f = self.m.instantiate(&pg.hole);
                    let pfs: Vec<Expr> = atoms
                        .iter()
                        .map(|a| self.mk_app_const("Int.omega_sign", vec![], vec![a.clone()]))
                        .collect();
                    return self.close(g, &Expr::apps(f, pfs), pos);
                }
                self.m.rollback(mk);
                self.enter(g);
            }
        }
        for id in g.live.clone() {
            if self.omega_split.contains(&id) {
                continue;
            }
            let ty = self.m.instantiate(&self.m.locals[&id].ty.clone());
            let (h, args) = ty.unfold_apps();
            let hname = h.const_name().map(|n| n.to_string()).unwrap_or_default();
            // `¬(a ∨ b)` as `¬a` and `¬b` (a nested `∨` goal, leemath #27).
            if let Some(r) = self.omega_not_or(g, id, &ty, &gty, pos) {
                return r;
            }
            // `a ∨ b`, or `¬(a ∧ b)` as `¬a ∨ ¬b` when `a` is decidable.
            let (args, or_pf) = if hname == "Or" && args.len() == 2 {
                (args, Expr::fvar(id))
            } else {
                let inner = match (hname.as_str(), args.len(), ty.kind()) {
                    ("Not", 1, _) => Some(args[0].clone()),
                    (_, _, Kind::Pi(_, p, body))
                        if body.const_name().map(|n| &**n) == Some("False") && body.is_closed() =>
                    {
                        Some(p.clone())
                    }
                    _ => None,
                };
                let Some(inner) = inner else { continue };
                let (ih, iargs) = inner.unfold_apps();
                if ih.const_name().map(|n| &**n) != Some("And")
                    || iargs.len() != 2
                    || self.st.env.get("Omega.not_and_or").is_none()
                {
                    continue;
                }
                let dec = self.mk_app_const("Decidable", vec![], vec![iargs[0].clone()]);
                let live = self.m.live.clone();
                let Ok(Some(d)) = self.synth(&dec, &live, 0, pos) else {
                    continue;
                };
                let pf = self.mk_app_const(
                    "Omega.not_and_or",
                    vec![],
                    vec![iargs[0].clone(), iargs[1].clone(), d, Expr::fvar(id)],
                );
                let na = self.mk_app_const("Not", vec![], vec![iargs[0].clone()]);
                let nb = self.mk_app_const("Not", vec![], vec![iargs[1].clone()]);
                (vec![na, nb], pf)
            };
            self.omega_split.push(id);
            let mut ps = Vec::new();
            let mut ok = true;
            for x in [&args[0], &args[1]] {
                let ty = Expr::pi(lee_core::expr::Binder::new("h"), x.clone(), gty.clone());
                let pg = self.new_goal(ty);
                let sub = match self.intro1(&pg, None, pos) {
                    Ok(s) => s,
                    Err(_) => {
                        ok = false;
                        break;
                    }
                };
                let r = self.tac_omega(&sub, pos);
                self.enter(g);
                if r.is_err() {
                    ok = false;
                    break;
                }
                ps.push(self.m.instantiate(&pg.hole));
            }
            self.omega_split.pop();
            if !ok {
                self.m.rollback(mk);
                self.enter(g);
                continue;
            }
            let proof = self.mk_app_const(
                "Or.elim",
                vec![],
                vec![
                    args[0].clone(),
                    args[1].clone(),
                    gty.clone(),
                    or_pf,
                    ps[0].clone(),
                    ps[1].clone(),
                ],
            );
            return self.close(g, &proof, pos);
        }
        Err(e)
    }

    /// `omega` with a hypothesis `h : ¬(a ∨ b)` replaced by `¬a` and `¬b`;
    /// `None` when `h` is not of that shape or `omega` still fails.
    fn omega_not_or(
        &mut self,
        g: &Goal,
        id: u64,
        ty: &Expr,
        gty: &Expr,
        pos: Pos,
    ) -> Option<EResult<()>> {
        let inner = match (ty.unfold_apps(), ty.kind()) {
            ((h, a), _) if h.const_name().map(|n| &**n) == Some("Not") && a.len() == 1 => {
                a[0].clone()
            }
            (_, Kind::Pi(_, p, body))
                if body.const_name().map(|n| &**n) == Some("False") && body.is_closed() =>
            {
                p.clone()
            }
            _ => return None,
        };
        let (ih, iargs) = inner.unfold_apps();
        if ih.const_name().map(|n| &**n) != Some("Or")
            || iargs.len() != 2
            || self.st.env.get("Omega.not_or_l").is_none()
        {
            return None;
        }
        let mk = self.m.mark();
        let na = self.mk_app_const("Not", vec![], vec![iargs[0].clone()]);
        let nb = self.mk_app_const("Not", vec![], vec![iargs[1].clone()]);
        let ty2 = Expr::pi(
            lee_core::expr::Binder::new("ha"),
            na,
            Expr::pi(lee_core::expr::Binder::new("hb"), nb, gty.clone()),
        );
        self.omega_split.push(id);
        let pg = self.new_goal(ty2);
        let r = (|| {
            let s1 = self.intro1(&pg, None, pos)?;
            let s2 = self.intro1(&s1, None, pos)?;
            self.tac_omega(&s2, pos)
        })();
        self.omega_split.pop();
        self.enter(g);
        if r.is_err() {
            self.m.rollback(mk);
            self.enter(g);
            return None;
        }
        let f = self.m.instantiate(&pg.hole);
        let args = vec![iargs[0].clone(), iargs[1].clone(), Expr::fvar(id)];
        let pa = self.mk_app_const("Omega.not_or_l", vec![], args.clone());
        let pb = self.mk_app_const("Omega.not_or_r", vec![], args);
        let proof = Expr::apps(f, [pa, pb]);
        Some(self.close(g, &proof, pos))
    }

    fn tac_omega_plain(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        if self.st.env.get("Omega.contra").is_none() {
            return err(pos, "`omega` needs `import Std.Arith`");
        }
        // Introduce hypotheses and negations.
        let mut cur = g.clone();
        loop {
            self.enter(&cur);
            let ty = self.goal_ty(&cur);
            // `(fun k => k ≤ n) a` as `a ≤ n`.
            if matches!(ty.head().kind(), Kind::Lam(..)) {
                let t2 = head_beta(&ty);
                let ng = self.new_goal(t2);
                self.close(&cur, &ng.hole.clone(), pos)?;
                cur = ng;
                continue;
            }
            let head = ty.head().const_name().map(|n| n.to_string());
            // An `Int` goal `a ≤ b`, `a < b`, `a = b`: refute its negation.
            if let Some((ng_ty, lemma, a, b)) = self.omega_int_goal(&ty) {
                let ng = self.new_goal(ng_ty);
                let pf = self.mk_app_const(&lemma, vec![], vec![a, b, ng.hole.clone()]);
                self.close(&cur, &pf, pos)?;
                cur = ng;
                continue;
            }
            let intro = match ty.kind() {
                Kind::Pi(..) => true,
                _ => matches!(head.as_deref(), Some("Not") | Some("Ne")),
            };
            if !intro {
                break;
            }
            cur = self.intro1(&cur, None, pos)?;
        }
        self.enter(&cur);
        let mut facts = Vec::new();
        let mut nes = Vec::new();
        for id in cur.live.clone() {
            let ty = head_beta(&self.m.instantiate(&self.m.locals[&id].ty.clone()));
            let (f, n) = self.omega_facts(&ty, Expr::fvar(id));
            facts.extend(f);
            nes.extend(n);
        }
        let ty = self.goal_ty(&cur);
        // `x / k`, `x % k` with a literal `k ≥ 1`: bound them.
        let mut terms: Vec<Expr> = vec![ty.clone()];
        for (l, r, _) in facts.iter().chain(&nes) {
            terms.push(self.m.instantiate(l));
            terms.push(self.m.instantiate(r));
        }
        self.omega_nes = nes;
        let extra = self.omega_div_facts(&terms, pos)?;
        facts.extend(extra);
        let (h, args) = ty.unfold_apps();
        let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
        let one = |s: &Self, a: &Expr| s.nat_add1(a);
        let proof = match (name.as_str(), args.len()) {
            ("False", 0) => self.omega_refute(&facts, pos)?,
            ("LE.le", 4) if self.is_nat(&args[0]) => {
                self.omega_le(&facts, &args[2], &args[3], pos)?
            }
            ("LT.lt", 4) if self.is_nat(&args[0]) => {
                let a1 = one(self, &args[2]);
                self.omega_le(&facts, &a1, &args[3], pos)?
            }
            ("Eq", 3) if self.is_nat(&args[0]) => {
                let p1 = self.omega_le(&facts, &args[1], &args[2], pos)?;
                let p2 = self.omega_le(&facts, &args[2], &args[1], pos)?;
                self.mk_app_const(
                    "Nat.le_antisymm",
                    vec![],
                    vec![args[1].clone(), args[2].clone(), p1, p2],
                )
            }
            // `a ∨ b`: `b` from `¬a`, else `a` from `¬b`. `a ∧ b`: both.
            ("Or", 2) => {
                let mut found = None;
                for (side, lemma) in [(0, "Omega.or_of_not"), (1, "Omega.or_of_not_right")] {
                    let (x, y) = (args[side].clone(), args[1 - side].clone());
                    let not_x = self.mk_app_const("Not", vec![], vec![x.clone()]);
                    let ty = Expr::pi(lee_core::expr::Binder::new("h"), not_x, y);
                    let sub = self.new_goal(ty);
                    let r = self.tac_omega(&sub, pos);
                    self.enter(&cur);
                    if r.is_ok() {
                        found = Some((x, self.m.instantiate(&sub.hole), lemma));
                        break;
                    }
                }
                let Some((x, p, lemma)) = found else {
                    return err(pos, "`omega` could not prove either side of the `∨` from the negation of the other");
                };
                let dec = self.mk_app_const("Decidable", vec![], vec![x]);
                let live = self.m.live.clone();
                let Some(d) = self.synth(&dec, &live, 0, pos)? else {
                    return err(pos, "`omega`: cannot decide a side of `∨`");
                };
                self.mk_app_const(lemma, vec![], vec![args[0].clone(), args[1].clone(), d, p])
            }
            // `a ↔ b`: `a → b` and `b → a`.
            ("Iff", 2) => {
                let mut ps = Vec::new();
                for (x, y) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                    let ty = Expr::pi(lee_core::expr::Binder::new("h"), x.clone(), y.clone());
                    let sub = self.new_goal(ty);
                    self.tac_omega(&sub, pos)?;
                    self.enter(&cur);
                    ps.push(self.m.instantiate(&sub.hole));
                }
                let (pa, pb) = (ps[0].clone(), ps[1].clone());
                self.mk_app_const(
                    "Iff.intro",
                    vec![],
                    vec![args[0].clone(), args[1].clone(), pa, pb],
                )
            }
            ("And", 2) => {
                let mut ps = Vec::new();
                for a in &args {
                    let sub = self.new_goal(a.clone());
                    self.tac_omega(&sub, pos)?;
                    self.enter(&cur);
                    ps.push(self.m.instantiate(&sub.hole));
                }
                let (pa, pb) = (ps[0].clone(), ps[1].clone());
                self.mk_app_const(
                    "And.intro",
                    vec![],
                    vec![args[0].clone(), args[1].clone(), pa, pb],
                )
            }
            // Any other goal: from contradictory hypotheses, as Lean's
            // `omega` does.
            _ => {
                let Ok(f) = self.omega_refute(&facts, pos) else {
                    return err(
                        pos,
                        "`omega`: the goal is not `False`, `≤`, `<`, `=` over `Nat`, `∧` or `∨` of them, and the hypotheses are not contradictory",
                    );
                };
                let ty = self.m.instantiate(&ty);
                let lvl = merr(pos, self.m.sort_level(&ty))?;
                self.mk_app_const("False.elim", vec![lvl], vec![ty, f])
            }
        };
        self.close(&cur, &proof, pos)
    }

    /// Facts about the divisions and remainders by literals in `terms`:
    /// `x % k = x - k * (x / k)`, `k * (x / k) ≤ x`, `x < k * (x / k) + k`.
    fn omega_div_facts(&mut self, terms: &[Expr], pos: Pos) -> EResult<Vec<(Expr, Expr, Expr)>> {
        if self.st.env.get("Nat.div_mul_le").is_none() {
            return Ok(vec![]);
        }
        let mut found: Vec<(bool, Expr, u64)> = Vec::new();
        let mut stack: Vec<Expr> = terms.to_vec();
        let mut out = Vec::new();
        let mut shifted: Vec<(Expr, u64)> = Vec::new();
        while let Some(t) = stack.pop() {
            if !t.is_closed() {
                continue;
            }
            let (h, args) = t.unfold_apps();
            let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
            let op = match (name.as_str(), args.len()) {
                ("Div.div", 4) | ("HDiv.hDiv", 6) if self.is_nat(&args[0]) => Some(false),
                ("Mod.mod", 4) | ("HMod.hMod", 6) if self.is_nat(&args[0]) => Some(true),
                _ => None,
            };
            if let Some(is_mod) = op {
                let n = args.len();
                if let Some(k) = nat_lit(&args[n - 1]).filter(|k| *k >= 1) {
                    let x = args[n - 2].clone();
                    // `(t + c) % k = (t % k + c) % k` (`Nat.mod_add_mod`):
                    // the new remainder's quotient is bounded, so the
                    // search can split on it; `t` unbounded would leave
                    // `(t + c) / k` and `t / k` unrelated over the rationals.
                    if is_mod && !shifted.iter().any(|(y, j)| *y == x && *j == k) {
                        shifted.push((x.clone(), k));
                        if let Some((l, r, p)) = self.omega_shift_fact(&x, k, pos)? {
                            stack.push(l);
                            stack.push(r);
                            let ty = self.infer(&p, pos)?;
                            let ty = self.m.instantiate(&ty);
                            out.extend(self.omega_facts(&ty, p).0);
                        }
                    }
                    if !found
                        .iter()
                        .any(|(m, y, j)| *m == is_mod && *y == x && *j == k)
                    {
                        found.push((is_mod, x.clone(), k));
                        if is_mod && !found.iter().any(|(m, y, j)| !*m && *y == x && *j == k) {
                            found.push((false, x, k));
                        }
                    }
                }
            }
            if let Kind::App(..) = t.kind() {
                stack.push(h);
                stack.extend(args);
            }
        }
        // `x % a % b` with `b` dividing `a`: `x % a % b = x % b`
        // (`Nat.mod_mod_of_dvd`). The search alone cannot see it when `x`
        // is unbounded: the quotients would need integer reasoning.
        let mut nested: Vec<(Expr, Expr, u64, u64)> = Vec::new(); // y = x % a, x, a, b
        if self.st.env.get("Nat.mod_mod_of_dvd").is_some() {
            for (is_mod, y, b) in found.clone() {
                if !is_mod {
                    continue;
                }
                let (h, args) = y.unfold_apps();
                let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
                let n = args.len();
                if !matches!((name.as_str(), n), ("Mod.mod", 4) | ("HMod.hMod", 6))
                    || !self.is_nat(&args[0])
                {
                    continue;
                }
                let Some(a) = nat_lit(&args[n - 1]) else {
                    continue;
                };
                if a < b || a % b != 0 {
                    continue;
                }
                let x = args[n - 2].clone();
                for m in [true, false] {
                    if !found
                        .iter()
                        .any(|(m2, z, j)| *m2 == m && *z == x && *j == b)
                    {
                        found.push((m, x.clone(), b));
                    }
                }
                nested.push((y.clone(), x, a, b));
            }
        }
        for (y, x, a, b) in nested {
            let lit = |k: u64| Expr::nat(lee_core::bignum::BigNat::from_u64(k));
            let bool_ty = Expr::cnst("Bool".into(), vec![]);
            let tt = Expr::cnst("Bool.true".into(), vec![]);
            let hk =
                self.mk_app_const("Eq.refl", vec![Level::succ(Level::Zero)], vec![bool_ty, tt]);
            let zero_eq = self.mk_app_const(
                "Eq.refl",
                vec![Level::succ(Level::Zero)],
                vec![Expr::cnst("Nat".into(), vec![]), lit(0)],
            );
            let p = self.mk_app_const(
                "Nat.mod_mod_of_dvd",
                vec![],
                vec![x.clone(), lit(a), lit(b), hk, zero_eq],
            );
            // `u % k` with `y`'s own head and instance arguments.
            let (yh, yargs) = y.unfold_apps();
            let md = |u: &Expr, k: u64| {
                let mut v = yargs.to_vec();
                let n = v.len();
                v[n - 2] = u.clone();
                v[n - 1] = lit(k);
                Expr::apps(yh.clone(), v)
            };
            let lhs = md(&y, b);
            let rhs = md(&x, b);
            let nat = Expr::cnst("Nat".into(), vec![]);
            let ty = self.mk_app_const(
                "Eq",
                vec![Level::succ(Level::Zero)],
                vec![nat.clone(), lhs, rhs],
            );
            let pty = self.infer(&p, pos)?;
            let mk = self.m.mark();
            if matches!(self.defeq(&pty, &ty, pos), Ok(true)) {
                let (f, _) = self.omega_facts(&ty, p);
                out.extend(f);
            } else {
                self.m.rollback(mk);
            }
        }
        for (is_mod, x, k) in found {
            let kl = Expr::nat(lee_core::bignum::BigNat::from_u64(k));
            let bool_ty = Expr::cnst("Bool".into(), vec![]);
            let tt = Expr::cnst("Bool.true".into(), vec![]);
            let hk =
                self.mk_app_const("Eq.refl", vec![Level::succ(Level::Zero)], vec![bool_ty, tt]);
            let proofs = if is_mod {
                // `x % k + k * (x / k) = x` is linear; `x % k = x - …` would
                // make the search split on the subtraction.
                if self.st.env.get("Nat.mod_add_div_mul").is_some() {
                    vec![self.mk_app_const("Nat.mod_add_div_mul", vec![], vec![x, kl, hk])]
                } else {
                    vec![self.mk_app_const("Nat.mod_eq_sub", vec![], vec![x, kl])]
                }
            } else {
                vec![
                    self.mk_app_const(
                        "Nat.div_mul_le",
                        vec![],
                        vec![x.clone(), kl.clone(), hk.clone()],
                    ),
                    self.mk_app_const("Nat.lt_div_mul_add", vec![], vec![x, kl, hk]),
                ]
            };
            for p in proofs {
                let ty = self.infer(&p, pos)?;
                let ty = self.m.instantiate(&ty);
                let (f, _) = self.omega_facts(&ty, p);
                out.extend(f);
            }
        }
        Ok(out)
    }

    /// For `x = t + c` (`c` a literal, `t` not itself a remainder by `k`):
    /// the fact `(t % k + c) % k = (t + c) % k`: its two sides and proof.
    fn omega_shift_fact(
        &mut self,
        x: &Expr,
        k: u64,
        pos: Pos,
    ) -> EResult<Option<(Expr, Expr, Expr)>> {
        if self.st.env.get("Nat.mod_add_mod").is_none() {
            return Ok(None);
        }
        let (h, args) = x.unfold_apps();
        let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
        let n = args.len();
        // `(k * t) % k = 0` (`Nat.mul_mod_self`).
        if matches!((name.as_str(), n), ("Mul.mul", 4) | ("HMul.hMul", 6))
            && self.is_nat(&args[0])
            && nat_lit(&args[n - 2]) == Some(k)
            && self.st.env.get("Nat.mul_mod_self").is_some()
        {
            let lit = |v: u64| Expr::nat(lee_core::bignum::BigNat::from_u64(v));
            let bool_ty = Expr::cnst("Bool".into(), vec![]);
            let tt = Expr::cnst("Bool.true".into(), vec![]);
            let hk =
                self.mk_app_const("Eq.refl", vec![Level::succ(Level::Zero)], vec![bool_ty, tt]);
            let p = self.mk_app_const(
                "Nat.mul_mod_self",
                vec![],
                vec![args[n - 1].clone(), lit(k), hk],
            );
            let ty = self.infer(&p, pos)?;
            let ty = self.m.instantiate(&ty);
            let (_, a) = ty.unfold_apps();
            return Ok((a.len() == 3).then(|| (a[1].clone(), a[2].clone(), p)));
        }
        if !matches!((name.as_str(), n), ("Add.add", 4) | ("HAdd.hAdd", 6))
            || !self.is_nat(&args[0])
        {
            return Ok(None);
        }
        let Some(c) = nat_lit(&args[n - 1]).filter(|c| *c >= 1) else {
            return Ok(None);
        };
        let t = args[n - 2].clone();
        let (th, targs) = t.unfold_apps();
        let tname = th.const_name().map(|n| n.to_string()).unwrap_or_default();
        if matches!(tname.as_str(), "Mod.mod" | "HMod.hMod")
            && targs.last().and_then(nat_lit) == Some(k)
        {
            return Ok(None);
        }
        let lit = |v: u64| Expr::nat(lee_core::bignum::BigNat::from_u64(v));
        let bool_ty = Expr::cnst("Bool".into(), vec![]);
        let tt = Expr::cnst("Bool.true".into(), vec![]);
        let hk = self.mk_app_const("Eq.refl", vec![Level::succ(Level::Zero)], vec![bool_ty, tt]);
        let p = self.mk_app_const("Nat.mod_add_mod", vec![], vec![t, lit(c), lit(k), hk]);
        let ty = self.infer(&p, pos)?;
        let ty = self.m.instantiate(&ty);
        let (_, a) = ty.unfold_apps();
        if a.len() != 3 {
            return Ok(None);
        }
        Ok(Some((a[1].clone(), a[2].clone(), p)))
    }

    /// Two atoms of `omega` or `ring` are the same: definitionally equal,
    /// with the same head. Division and remainder (`x % 16 % 8` against
    /// `x % 8`) are compared argument by argument instead: definitional
    /// equality would unfold `Nat.mod` on a variable, which does not end
    /// within the step limit.
    fn omega_same(&mut self, a: &Expr, b: &Expr, pos: Pos) -> bool {
        if a == b {
            return true;
        }
        if a.head() != b.head() {
            return false;
        }
        let divmod = a.head().const_name().is_some_and(|n| {
            matches!(
                &**n,
                "HDiv.hDiv" | "HMod.hMod" | "Div.div" | "Mod.mod" | "Nat.div" | "Nat.mod"
            )
        });
        if divmod {
            let (_, xs) = a.unfold_apps();
            let (_, ys) = b.unfold_apps();
            return xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| self.omega_same(x, y, pos));
        }
        let mk = self.m.mark();
        let ok = matches!(self.defeq(a, b, pos), Ok(true));
        if !ok {
            self.m.rollback(mk);
        }
        ok
    }

    fn is_nat(&self, e: &Expr) -> bool {
        e.const_name().map(|n| &**n) == Some("Nat")
    }

    fn nat_add1(&self, a: &Expr) -> Expr {
        self.mk_app_const(
            "Add.add",
            vec![Level::Zero],
            vec![
                Expr::cnst("Nat".into(), vec![]),
                Expr::cnst("instAddNat".into(), vec![]),
                a.clone(),
                Expr::nat(lee_core::bignum::BigNat::from_u64(1)),
            ],
        )
    }

    /// `a ≤ b` by refuting `b + 1 ≤ a`.
    fn omega_le(
        &mut self,
        facts: &[(Expr, Expr, Expr)],
        a: &Expr,
        b: &Expr,
        pos: Pos,
    ) -> EResult<Expr> {
        let b1 = self.nat_add1(b);
        let hty = self.mk_app_const(
            "LE.le",
            vec![Level::Zero],
            vec![
                Expr::cnst("Nat".into(), vec![]),
                Expr::cnst("instLENat".into(), vec![]),
                b1.clone(),
                a.clone(),
            ],
        );
        let h = self.m.push_local("h✝", hty, None, BinderInfo::Default);
        let mut fs = facts.to_vec();
        fs.push((b1, a.clone(), h.clone()));
        let r = self.omega_refute(&fs, pos);
        let lam = r.map(|p| self.m.mk_lam(std::slice::from_ref(&h), p));
        self.m.pop_locals(1);
        Ok(self.mk_app_const(
            "Omega.by_contra_le",
            vec![],
            vec![a.clone(), b.clone(), lam?],
        ))
    }

    /// The facts `lhs ≤ rhs` a hypothesis of type `ty` gives, with proofs,
    /// and the disequalities `a ≠ b`.
    #[allow(clippy::type_complexity)]
    /// The atoms of the `Int` facts in the context and the goal.
    fn omega_int_atoms(&mut self, g: &Goal) -> Vec<Expr> {
        let mut tys = vec![self.goal_ty(g)];
        for id in g.live.clone() {
            tys.push(self.m.instantiate(&self.m.locals[&id].ty.clone()));
        }
        let mut atoms: Vec<Expr> = Vec::new();
        let mut stack = tys;
        while let Some(t) = stack.pop() {
            let t = head_beta(&t);
            if let Kind::Pi(_, p, b) = t.kind() {
                stack.push(p.clone());
                if b.is_closed() {
                    stack.push(b.clone());
                }
                continue;
            }
            let (h, args) = t.unfold_apps();
            let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
            let sides: Vec<Expr> = match (name.as_str(), args.len()) {
                ("LE.le", 4) | ("LT.lt", 4) if self.is_int_ty(&args[0]) => {
                    vec![args[2].clone(), args[3].clone()]
                }
                ("Eq", 3) | ("Ne", 3) if self.is_int_ty(&args[0]) => {
                    vec![args[1].clone(), args[2].clone()]
                }
                ("Not", 1) => {
                    stack.push(args[0].clone());
                    vec![]
                }
                ("And", 2) | ("Or", 2) | ("Iff", 2) => {
                    stack.extend(args.iter().cloned());
                    vec![]
                }
                _ => vec![],
            };
            for sd in sides {
                let sd = self.m.instantiate(&sd);
                let pos = Pos::default();
                let mut same = |x: &Expr, y: &Expr| self.omega_same(x, y, pos);
                int_ring_reify(&sd, &mut atoms, &mut same);
            }
        }
        atoms
    }

    /// `omega` over `Int` is on when `Std.Int` is imported.
    fn omega_int_on(&self) -> bool {
        self.omega_phase != 1 && self.st.env.get("Int.omega_le").is_some()
    }

    fn is_int_ty(&self, e: &Expr) -> bool {
        e.const_name().map(|n| &**n) == Some("Int")
    }

    /// An `Int` goal as the goal of refuting its negation: `a ≤ b` from
    /// `b < a → False` (`Int.lin_goal_le`), `a < b` from `b ≤ a → False`,
    /// `a = b` from `a < b ∨ b < a → False`.
    fn omega_int_goal(&mut self, ty: &Expr) -> Option<(Expr, String, Expr, Expr)> {
        if !self.omega_int_on() {
            return None;
        }
        let (hd, args) = ty.unfold_apps();
        let name = hd.const_name().map(|n| n.to_string()).unwrap_or_default();
        let f = Expr::cnst("False".into(), vec![]);
        let arrow = |p: Expr| Expr::pi(lee_core::expr::Binder::new("h"), p, f.clone());
        match (name.as_str(), args.len()) {
            ("LE.le", 4) if self.is_int_ty(&args[0]) => {
                let (a, b) = (args[2].clone(), args[3].clone());
                let lt = self.int_rel("LT.lt", &b, &a);
                Some((arrow(lt), "Int.lin_goal_le".into(), a, b))
            }
            ("LT.lt", 4) if self.is_int_ty(&args[0]) => {
                let (a, b) = (args[2].clone(), args[3].clone());
                let le = self.int_rel("LE.le", &b, &a);
                Some((arrow(le), "Int.lin_goal_lt".into(), a, b))
            }
            _ => None,
        }
    }

    /// `a < b` or `a ≤ b` over `Int`, with the instances `Std.Int` declares.
    fn int_rel(&mut self, rel: &str, a: &Expr, b: &Expr) -> Expr {
        let int = Expr::cnst("Int".into(), vec![]);
        let cls = if rel == "LT.lt" { "LT" } else { "LE" };
        let inst_ty = Expr::app(Expr::cnst(cls.into(), vec![Level::Zero]), int.clone());
        let live = self.m.live.clone();
        let inst = self
            .synth(&inst_ty, &live, 0, Pos::default())
            .ok()
            .flatten()
            .unwrap_or_else(|| Expr::cnst(format!("Int.inst{cls}").as_str().into(), vec![]));
        Expr::apps(
            Expr::cnst(rel.into(), vec![Level::Zero]),
            [int, inst, a.clone(), b.clone()],
        )
    }

    /// An `Int` fact as facts over `Nat`: both sides as `Ring.ITerm`s,
    /// whose positive and negative parts are written out over the atoms'
    /// `Int.posPart` and `Int.negPart` (`Int.omega_le` and friends).
    #[allow(clippy::type_complexity)]
    fn omega_int_fact(
        &mut self,
        name: &str,
        args: &[Expr],
        h: &Expr,
    ) -> Option<(Vec<(Expr, Expr, Expr)>, Vec<(Expr, Expr, Expr)>)> {
        if !self.omega_int_on() {
            return None;
        }
        let (kind, a, b) = match (name, args.len()) {
            ("LE.le", 4) if self.is_int_ty(&args[0]) => ("le", &args[2], &args[3]),
            ("LT.lt", 4) if self.is_int_ty(&args[0]) => ("lt", &args[2], &args[3]),
            ("Eq", 3) if self.is_int_ty(&args[0]) => ("eq", &args[1], &args[2]),
            ("Ne", 3) if self.is_int_ty(&args[0]) => ("ne", &args[1], &args[2]),
            ("Not", 1) => {
                // `¬ a ≤ b` is `b < a`, `¬ a < b` is `b ≤ a` (`Int.not_le`).
                let (ih, iargs) = args[0].unfold_apps();
                let iname = ih.const_name().map(|n| n.to_string()).unwrap_or_default();
                let (rel, lemma) = match (iname.as_str(), iargs.len()) {
                    ("LE.le", 4) if self.is_int_ty(&iargs[0]) => ("LT.lt", "Int.not_le"),
                    ("LT.lt", 4) if self.is_int_ty(&iargs[0]) => ("LE.le", "Int.not_lt"),
                    ("Eq", 3) if self.is_int_ty(&iargs[0]) => {
                        return self.omega_int_fact("Ne", &iargs, h);
                    }
                    _ => return None,
                };
                let (x, y) = (iargs[2].clone(), iargs[3].clone());
                let iff = self.mk_app_const(lemma, vec![], vec![x.clone(), y.clone()]);
                let lhs = self.mk_app_const("Not", vec![], vec![args[0].clone()]);
                let rhs = self.int_rel(rel, &y, &x);
                let pf =
                    self.mk_app_const("Iff.mp", vec![], vec![lhs, rhs.clone(), iff, h.clone()]);
                let (rh, rargs) = rhs.unfold_apps();
                let rname = rh.const_name().map(|n| n.to_string()).unwrap_or_default();
                return self.omega_int_fact(&rname, &rargs, &pf);
            }
            _ => return None,
        };
        let (a, b) = (self.m.instantiate(a), self.m.instantiate(b));
        let mut atoms: Vec<Expr> = Vec::new();
        let (ta, tb) = {
            let pos = Pos::default();
            let mut same = |x: &Expr, y: &Expr| self.omega_same(x, y, pos);
            let ta = int_ring_reify(&a, &mut atoms, &mut same);
            let tb = int_ring_reify(&b, &mut atoms, &mut same);
            (ta, tb)
        };
        let int = Expr::cnst("Int".into(), vec![]);
        let mut ctx = Expr::app(
            Expr::cnst("List.nil".into(), vec![Level::Zero]),
            int.clone(),
        );
        for x in atoms.iter().rev() {
            ctx = Expr::apps(
                Expr::cnst("List.cons".into(), vec![Level::Zero]),
                [int.clone(), x.clone(), ctx],
            );
        }
        let part = |t: &Expr, s: bool| iterm_part_nat(t, s, &atoms);
        let add = |x: Expr, y: Expr| Expr::apps(Expr::cnst("Nat.add".into(), vec![]), [x, y]);
        let l = add(part(&ta, true), part(&tb, false));
        let r = add(part(&tb, true), part(&ta, false));
        let lemma = format!("Int.omega_{kind}");
        let pf = self.mk_app_const(&lemma, vec![], vec![ctx, ta, tb, h.clone()]);
        Some(match kind {
            "le" => (vec![(l, r, pf)], vec![]),
            "lt" => (vec![(self.nat_add1(&l), r, pf)], vec![]),
            "ne" => (vec![], vec![(l, r, pf)]),
            _ => {
                let nat = Expr::cnst("Nat".into(), vec![]);
                let symm = self.mk_app_const(
                    "Eq.symm",
                    vec![Level::succ(Level::Zero)],
                    vec![nat, l.clone(), r.clone(), pf.clone()],
                );
                let p1 = self.mk_app_const("Nat.le_of_eq", vec![], vec![l.clone(), r.clone(), pf]);
                let p2 =
                    self.mk_app_const("Nat.le_of_eq", vec![], vec![r.clone(), l.clone(), symm]);
                (vec![(l.clone(), r.clone(), p1), (r, l, p2)], vec![])
            }
        })
    }

    fn omega_facts(&mut self, ty: &Expr, h: Expr) -> (Vec<OmegaFact>, Vec<OmegaFact>) {
        let (hd, args) = ty.unfold_apps();
        let name = hd.const_name().map(|n| n.to_string()).unwrap_or_default();
        // `a ∧ b`: both.
        if name == "And" && args.len() == 2 {
            let (a, b) = (args[0].clone(), args[1].clone());
            let l = self.mk_app_const("And.left", vec![], vec![a.clone(), b.clone(), h.clone()]);
            let r = self.mk_app_const("And.right", vec![], vec![a.clone(), b.clone(), h]);
            let (mut f1, mut n1) = self.omega_facts(&a, l);
            let (f2, n2) = self.omega_facts(&b, r);
            f1.extend(f2);
            n1.extend(n2);
            return (f1, n1);
        }
        if let Some(r) = self.omega_int_fact(&name, &args, &h) {
            return r;
        }
        let le = match (name.as_str(), args.len()) {
            ("LE.le", 4) if self.is_nat(&args[0]) => vec![(args[2].clone(), args[3].clone(), h)],
            ("LT.lt", 4) if self.is_nat(&args[0]) => {
                vec![(self.nat_add1(&args[2]), args[3].clone(), h)]
            }
            ("Eq", 3) if self.is_nat(&args[0]) => {
                let (a, b) = (args[1].clone(), args[2].clone());
                let symm = self.mk_app_const(
                    "Eq.symm",
                    vec![Level::succ(Level::Zero)],
                    vec![args[0].clone(), a.clone(), b.clone(), h.clone()],
                );
                vec![
                    (
                        a.clone(),
                        b.clone(),
                        self.mk_app_const("Nat.le_of_eq", vec![], vec![a.clone(), b.clone(), h]),
                    ),
                    (
                        b.clone(),
                        a.clone(),
                        self.mk_app_const("Nat.le_of_eq", vec![], vec![b, a, symm]),
                    ),
                ]
            }
            ("Ne", 3) if self.is_nat(&args[0]) => {
                return (vec![], vec![(args[1].clone(), args[2].clone(), h)]);
            }
            ("Not", 1) => return self.omega_not(&args[0], h),
            _ => match ty.kind() {
                Kind::Pi(_, p, body)
                    if body.const_name().map(|n| &**n) == Some("False") && body.is_closed() =>
                {
                    return self.omega_not(p, h);
                }
                _ => vec![],
            },
        };
        (le, vec![])
    }

    #[allow(clippy::type_complexity)]
    fn omega_not(
        &mut self,
        p: &Expr,
        h: Expr,
    ) -> (Vec<(Expr, Expr, Expr)>, Vec<(Expr, Expr, Expr)>) {
        let (hd, args) = p.unfold_apps();
        let name = hd.const_name().map(|n| n.to_string()).unwrap_or_default();
        match (name.as_str(), args.len()) {
            ("LE.le", 4) if self.is_nat(&args[0]) => {
                let (a, b) = (args[2].clone(), args[3].clone());
                let pf = self.mk_app_const(
                    "Nat.succ_le_of_not_le",
                    vec![],
                    vec![a.clone(), b.clone(), h],
                );
                (vec![(self.nat_add1(&b), a, pf)], vec![])
            }
            ("LT.lt", 4) if self.is_nat(&args[0]) => {
                let (a, b) = (args[2].clone(), args[3].clone());
                let pf =
                    self.mk_app_const("Nat.le_of_not_lt", vec![], vec![a.clone(), b.clone(), h]);
                (vec![(b, a, pf)], vec![])
            }
            ("Eq", 3) if self.is_nat(&args[0]) => {
                (vec![], vec![(args[1].clone(), args[2].clone(), h)])
            }
            _ => (vec![], vec![]),
        }
    }

    fn le_ty(&self, a: &Expr, b: &Expr) -> Expr {
        self.mk_app_const(
            "LE.le",
            vec![Level::Zero],
            vec![
                Expr::cnst("Nat".into(), vec![]),
                Expr::cnst("instLENat".into(), vec![]),
                a.clone(),
                b.clone(),
            ],
        )
    }

    fn eq_nat(&self, a: &Expr, b: &Expr) -> Expr {
        self.mk_app_const(
            "Eq",
            vec![Level::succ(Level::Zero)],
            vec![Expr::cnst("Nat".into(), vec![]), a.clone(), b.clone()],
        )
    }

    /// Refutes the facts, splitting on `a - b` and on `a ≠ b` when a
    /// linear combination alone does not do.
    fn omega_refute(&mut self, facts: &[(Expr, Expr, Expr)], pos: Pos) -> EResult<Expr> {
        let mut facts = facts.to_vec();
        let extra = self.omega_tighten(&facts);
        facts.extend(extra);
        let facts = &facts[..];
        if let Some(p) = self.omega_mod(facts) {
            return Ok(p);
        }
        if let Some(p) = self.omega_elim(facts) {
            return Ok(p);
        }
        let nes = self.omega_nes.clone();
        self.omega_search(facts, &nes, &[], 0, pos)
    }

    /// Tightened facts: a fact `cl + g P ≤ cr + g Q` whose variables'
    /// coefficients have a gcd `g ≥ 2` gives `⌈(cl - cr)/g⌉ + P ≤
    /// ⌊(cr - cl)/g⌋ + Q` (`Omega.tighten`), which Fourier–Motzkin over the
    /// rationals would not find (`1 ≤ 3x + 6y - 3z ≤ 2` over `Int`).
    fn omega_tighten(&mut self, facts: &[(Expr, Expr, Expr)]) -> Vec<(Expr, Expr, Expr)> {
        let mut out = Vec::new();
        if self.st.env.get("Omega.tighten").is_none() {
            return out;
        }
        for (l, r, pf) in facts {
            let (l, r) = (self.m.instantiate(l), self.m.instantiate(r));
            let mut atoms: Vec<Expr> = Vec::new();
            let mut same = |a: &Expr, b: &Expr| a == b;
            let (tl, pl) = omega_reify(&l, &mut atoms, &mut same);
            let (tr, pr) = omega_reify(&r, &mut atoms, &mut same);
            if pl.iter().chain(&pr).any(|c| *c < 0) {
                continue;
            }
            let g = pl
                .iter()
                .skip(1)
                .chain(pr.iter().skip(1))
                .fold(0i128, |g, &c| gcd(g, c));
            let cl = pl.first().copied().unwrap_or(0);
            let cr = pr.first().copied().unwrap_or(0);
            if g < 2 || (cl - cr) % g == 0 || g > (1i128 << 62) {
                continue;
            }
            let div = |p: &[i128]| {
                let mut q: Vec<i128> = p.iter().map(|x| x / g).collect();
                if q.is_empty() {
                    q.push(0);
                }
                q[0] = 0;
                q
            };
            let (pp, qq) = (div(&pl), div(&pr));
            let u = (cl - cr).max(0) + g - 1;
            let u = u / g;
            let v = (cr - cl).max(0) / g;
            let lit = |k: i128| Expr::nat(lee_core::bignum::BigNat::from_u64(k as u64));
            let side = |k: i128, p: &[i128]| {
                let mut e = lit(k);
                for (i, c) in p.iter().enumerate().skip(1) {
                    if *c != 0 {
                        let m = Expr::apps(
                            Expr::cnst("Nat.mul".into(), vec![]),
                            [lit(*c), atoms[i - 1].clone()],
                        );
                        e = Expr::apps(Expr::cnst("Nat.add".into(), vec![]), [e, m]);
                    }
                }
                e
            };
            let (l2, r2) = (side(u, &pp), side(v, &qq));
            let mut atoms2 = atoms.clone();
            let (ta2, _) = omega_reify(&l2, &mut atoms2, &mut same);
            let (tb2, _) = omega_reify(&r2, &mut atoms2, &mut same);
            if atoms2.len() != atoms.len() {
                continue;
            }
            let nat = Expr::cnst("Nat".into(), vec![]);
            let list = |xs: &[i128]| {
                let mut e = Expr::app(
                    Expr::cnst("List.nil".into(), vec![Level::Zero]),
                    nat.clone(),
                );
                for x in xs.iter().rev() {
                    e = Expr::apps(
                        Expr::cnst("List.cons".into(), vec![Level::Zero]),
                        [nat.clone(), lit(*x), e],
                    );
                }
                e
            };
            let mut ctx = Expr::app(
                Expr::cnst("List.nil".into(), vec![Level::Zero]),
                nat.clone(),
            );
            for a in atoms.iter().rev() {
                ctx = Expr::apps(
                    Expr::cnst("List.cons".into(), vec![Level::Zero]),
                    [nat.clone(), a.clone(), ctx],
                );
            }
            let t = self.mk_app_const(
                "Eq.refl",
                vec![Level::succ(Level::Zero)],
                vec![
                    Expr::cnst("Bool".into(), vec![]),
                    Expr::cnst("Bool.true".into(), vec![]),
                ],
            );
            let proof = self.mk_app_const(
                "Omega.tighten",
                vec![],
                vec![
                    ctx,
                    tl,
                    tr,
                    ta2,
                    tb2,
                    lit(g),
                    lit(cl),
                    lit(cr),
                    list(&pp),
                    list(&qq),
                    t.clone(),
                    t.clone(),
                    t.clone(),
                    t.clone(),
                    t,
                    pf.clone(),
                ],
            );
            out.push((l2, r2, proof));
        }
        out
    }

    /// An equation `l = r` (the facts `l ≤ r` and `r ≤ l`) with no
    /// solution in `Nat` because, with `g` the gcd of the variables'
    /// coefficients on both sides, the constants differ modulo `g`
    /// (`3 * x = 3 * y + 1`). Fourier–Motzkin works over the rationals and
    /// misses these.
    fn omega_mod(&mut self, facts: &[(Expr, Expr, Expr)]) -> Option<Expr> {
        let facts: Vec<(Expr, Expr, Expr)> = facts
            .iter()
            .map(|(l, r, p)| (self.m.instantiate(l), self.m.instantiate(r), p.clone()))
            .collect();
        for (i, (l, r, p1)) in facts.iter().enumerate() {
            let Some((_, _, p2)) = facts[i + 1..].iter().find(|(l2, r2, _)| l2 == r && r2 == l)
            else {
                continue;
            };
            let mut atoms: Vec<Expr> = Vec::new();
            let mut same = |a: &Expr, b: &Expr| a == b;
            let (tl, pl) = omega_reify(l, &mut atoms, &mut same);
            let (tr, pr) = omega_reify(r, &mut atoms, &mut same);
            if pl.iter().chain(&pr).any(|c| *c < 0) {
                continue;
            }
            let g = pl
                .iter()
                .skip(1)
                .chain(pr.iter().skip(1))
                .fold(0i128, |g, &c| gcd(g, c));
            if g < 2 || pl.first().copied().unwrap_or(0) % g == pr.first().copied().unwrap_or(0) % g
            {
                continue;
            }
            let lit = |k: i128| Expr::nat(lee_core::bignum::BigNat::from_u64(k as u64));
            let nat = Expr::cnst("Nat".into(), vec![]);
            let list = |xs: &[i128]| {
                let mut e = Expr::app(
                    Expr::cnst("List.nil".into(), vec![Level::Zero]),
                    nat.clone(),
                );
                for x in xs.iter().rev() {
                    e = Expr::apps(
                        Expr::cnst("List.cons".into(), vec![Level::Zero]),
                        [nat.clone(), lit(*x), e],
                    );
                }
                e
            };
            let split = |p: &[i128]| {
                let c = p.first().copied().unwrap_or(0);
                let mut q: Vec<i128> = p.iter().map(|x| x / g).collect();
                if q.is_empty() {
                    q.push(0);
                }
                (c % g, q)
            };
            let (ra, pa) = split(&pl);
            let (rb, qb) = split(&pr);
            let mut ctx = Expr::app(
                Expr::cnst("List.nil".into(), vec![Level::Zero]),
                nat.clone(),
            );
            for a in atoms.iter().rev() {
                ctx = Expr::apps(
                    Expr::cnst("List.cons".into(), vec![Level::Zero]),
                    [nat.clone(), a.clone(), ctx],
                );
            }
            let bool_ = Expr::cnst("Bool".into(), vec![]);
            let refl = |b: &str| {
                self.mk_app_const(
                    "Eq.refl",
                    vec![Level::succ(Level::Zero)],
                    vec![bool_.clone(), Expr::cnst(b.into(), vec![])],
                )
            };
            let (t, f) = (refl("Bool.true"), refl("Bool.false"));
            return Some(self.mk_app_const(
                "Omega.mod_contra",
                vec![],
                vec![
                    ctx,
                    tl,
                    tr,
                    lit(g),
                    lit(ra),
                    lit(rb),
                    list(&pa),
                    list(&qb),
                    t.clone(),
                    t.clone(),
                    t.clone(),
                    t,
                    f,
                    p1.clone(),
                    p2.clone(),
                ],
            ));
        }
        None
    }

    /// Equality elimination: combine the equations among the facts (pairs
    /// `l ≤ r`, `r ≤ l`) with integer multipliers, substituting variables
    /// with coefficient ±1, until one has no solution because the gcd `g`
    /// of its variables' coefficients does not divide its constant
    /// (`x = 3 * y` and `x % 3 = 1`). The certificate is the two sums and
    /// `Omega.mod_contra_common`.
    fn omega_elim(&mut self, facts: &[(Expr, Expr, Expr)]) -> Option<Expr> {
        self.st.env.get("Omega.mod_contra_common")?;
        let facts: Vec<(Expr, Expr, Expr)> = facts
            .iter()
            .map(|(l, r, p)| (self.m.instantiate(l), self.m.instantiate(r), p.clone()))
            .collect();
        let mut atoms: Vec<Expr> = Vec::new();
        let mut same = |a: &Expr, b: &Expr| a == b;
        let mut reified: Vec<(Expr, Vec<i128>)> = Vec::new();
        for (l, r, _) in &facts {
            reified.push(omega_reify(l, &mut atoms, &mut same));
            reified.push(omega_reify(r, &mut atoms, &mut same));
        }
        let width = atoms.len() + 1;
        let diff = |i: usize| -> Vec<i128> {
            let mut d = vec![0i128; width];
            for (t, c) in reified[2 * i].1.iter().enumerate() {
                d[t] += c;
            }
            for (t, c) in reified[2 * i + 1].1.iter().enumerate() {
                d[t] -= c;
            }
            d
        };
        // Equations: `l ≤ r` with `r ≤ l`, or with any fact whose `l - r`
        // is the opposite (`a ≤ b` and `b + 1 ≤ a + 1`, from `¬ a < b`).
        let mut eqs: Vec<(usize, usize)> = Vec::new();
        let mut loose = false;
        for (i, (l, r, _)) in facts.iter().enumerate() {
            if eqs.iter().any(|(a, b)| *a == i || *b == i) {
                continue;
            }
            let free = |j: &usize| !eqs.iter().any(|(a, b)| a == j || b == j);
            if let Some(j) =
                (i + 1..facts.len()).find(|&j| &facts[j].0 == r && &facts[j].1 == l && free(&j))
            {
                eqs.push((i, j));
                continue;
            }
            if self.st.env.get("Omega.mod_contra_pair").is_none() {
                continue;
            }
            let di = diff(i);
            if di.iter().all(|c| *c == 0) {
                continue;
            }
            let neg: Vec<i128> = di.iter().map(|c| -c).collect();
            if let Some(j) = (i + 1..facts.len()).find(|&j| free(&j) && diff(j) == neg) {
                eqs.push((i, j));
                loose = true;
            }
        }
        if eqs.len() < 2 {
            return None;
        }
        let n = atoms.len();
        let pad = |v: &[i128]| {
            let mut w = vec![0i128; n + 1];
            w[..v.len()].copy_from_slice(v);
            w
        };
        // rows: coefficients of l - r, and the multipliers of the equations
        let m = eqs.len();
        let mut rows: Vec<(Vec<i128>, Vec<i128>)> = eqs
            .iter()
            .enumerate()
            .map(|(e, (i, _))| {
                let (a, b) = (pad(&reified[2 * i].1), pad(&reified[2 * i + 1].1));
                let d: Vec<i128> = a.iter().zip(&b).map(|(x, y)| x - y).collect();
                let mut mu = vec![0i128; m];
                mu[e] = 1;
                (d, mu)
            })
            .collect();
        let bad = |d: &[i128]| -> Option<i128> {
            let g = d[1..].iter().fold(0i128, |g, &c| gcd(g, c.abs()));
            if d[0] == 0 {
                return None;
            }
            if g == 0 {
                return Some(d[0].abs() + 1);
            }
            (g >= 2 && d[0] % g != 0).then_some(g)
        };
        let found = loop {
            if let Some((d, mu, g)) = rows
                .iter()
                .find_map(|(d, mu)| bad(d).map(|g| (d.clone(), mu.clone(), g)))
            {
                break Some((d, mu, g));
            }
            let Some((ri, v)) = rows
                .iter()
                .enumerate()
                .find_map(|(ri, (d, _))| (1..=n).find(|&v| d[v].abs() == 1).map(|v| (ri, v)))
            else {
                break None;
            };
            let (pd, pm) = rows.remove(ri);
            let sgn = pd[v];
            let mut ok = true;
            for (d, mu) in rows.iter_mut() {
                let c = d[v] * sgn;
                if c == 0 {
                    continue;
                }
                for (x, y) in d.iter_mut().zip(&pd).chain(mu.iter_mut().zip(&pm)) {
                    match c.checked_mul(*y).and_then(|t| x.checked_sub(t)) {
                        Some(z) if z.abs() < (1i128 << 60) => *x = z,
                        _ => ok = false,
                    }
                }
            }
            if !ok || rows.is_empty() {
                break None;
            }
        };
        let (_, mu, g) = found?;
        // The sums: `Σ μ·l ≤ Σ μ·r` and back, a negative μ swapping sides.
        let mut items1 = Vec::new();
        let mut items2 = Vec::new();
        let mut cl = vec![0i128; n + 1];
        let mut cr = vec![0i128; n + 1];
        for (e, &k) in mu.iter().enumerate() {
            if k == 0 {
                continue;
            }
            let (i, j) = eqs[e];
            let (fw, bw) = if k > 0 { (i, j) } else { (j, i) };
            let k = k.abs();
            let (l, r, p) = facts[fw].clone();
            items1.push((
                l,
                r,
                reified[2 * fw].0.clone(),
                reified[2 * fw + 1].0.clone(),
                p,
                k,
            ));
            let (l, r, p) = facts[bw].clone();
            items2.push((
                l,
                r,
                reified[2 * bw].0.clone(),
                reified[2 * bw + 1].0.clone(),
                p,
                k,
            ));
            for (t, c) in pad(&reified[2 * fw].1).iter().enumerate() {
                cl[t] += k * c;
            }
            for (t, c) in pad(&reified[2 * fw + 1].1).iter().enumerate() {
                cr[t] += k * c;
            }
        }
        let (_, _, ta, tb, p1) = self.omega_sum(items1);
        let (_, _, tc, td, p2) = self.omega_sum(items2);
        let common: Vec<i128> = cl.iter().zip(&cr).map(|(a, b)| *a.min(b)).collect();
        let split = |c: &[i128]| {
            let rest: Vec<i128> = c.iter().zip(&common).map(|(a, b)| a - b).collect();
            let q: Vec<i128> = rest.iter().map(|x| x / g).collect();
            (rest[0] % g, q, rest[1..].iter().all(|x| x % g == 0))
        };
        let (ra, pa, oka) = split(&cl);
        let (rb, qb, okb) = split(&cr);
        if !oka || !okb || ra == rb {
            return None;
        }
        let lit = |k: i128| Expr::nat(lee_core::bignum::BigNat::from_u64(k as u64));
        let nat = Expr::cnst("Nat".into(), vec![]);
        let cons = |h: Expr, t: Expr| {
            Expr::apps(
                Expr::cnst("List.cons".into(), vec![Level::Zero]),
                [nat.clone(), h, t],
            )
        };
        let nil = Expr::app(
            Expr::cnst("List.nil".into(), vec![Level::Zero]),
            nat.clone(),
        );
        let list = |xs: &[i128]| xs.iter().rev().fold(nil.clone(), |t, x| cons(lit(*x), t));
        let ctx = atoms
            .iter()
            .rev()
            .fold(nil.clone(), |t, a| cons(a.clone(), t));
        let bool_ = Expr::cnst("Bool".into(), vec![]);
        let refl = |s: &Self, b: &str| {
            s.mk_app_const(
                "Eq.refl",
                vec![Level::succ(Level::Zero)],
                vec![bool_.clone(), Expr::cnst(b.into(), vec![])],
            )
        };
        let (t, f) = (refl(self, "Bool.true"), refl(self, "Bool.false"));
        if loose {
            return Some(self.mk_app_const(
                "Omega.mod_contra_pair",
                vec![],
                vec![
                    ctx,
                    ta,
                    tb,
                    tc,
                    td,
                    lit(g),
                    lit(ra),
                    lit(rb),
                    list(&common),
                    list(&pa),
                    list(&qb),
                    t.clone(),
                    t.clone(),
                    t.clone(),
                    t.clone(),
                    t,
                    f,
                    p1,
                    p2,
                ],
            ));
        }
        Some(self.mk_app_const(
            "Omega.mod_contra_common",
            vec![],
            vec![
                ctx,
                ta,
                tb,
                lit(g),
                lit(ra),
                lit(rb),
                list(&common),
                list(&pa),
                list(&qb),
                t.clone(),
                t.clone(),
                t.clone(),
                t,
                f,
                p1,
                p2,
            ],
        ))
    }

    fn omega_search(
        &mut self,
        facts: &[(Expr, Expr, Expr)],
        nes: &[(Expr, Expr, Expr)],
        split: &[Expr],
        depth: usize,
        pos: Pos,
    ) -> EResult<Expr> {
        let (found, atoms) = self.omega_fm(facts, pos);
        if let Some(p) = found {
            return Ok(p);
        }
        // The facts a split added may make an equation with no solution
        // in `Nat` (`s + 1 = 4 * (f - q)` once `s` is fixed).
        if depth > 0 {
            if let Some(p) = self.omega_mod(facts) {
                return Ok(p);
            }
            if let Some(p) = self.omega_elim(facts) {
                return Ok(p);
            }
        }
        if depth > 6 {
            return err(
                pos,
                "`omega` could not prove the goal (too many case splits)",
            );
        }
        let fls = Expr::cnst("False".into(), vec![]);
        let sub = atoms.iter().find(|a| {
            let (h, args) = a.unfold_apps();
            h.const_name().map(|n| &**n) == Some("Sub.sub")
                && args.len() == 4
                && self.is_nat(&args[0])
                && !split.contains(a)
        });
        if let Some(t) = sub.cloned() {
            let (_, args) = t.unfold_apps();
            let (a, b) = (args[2].clone(), args[3].clone());
            let mut split2 = split.to_vec();
            split2.push(t.clone());
            // b ≤ a and a - b + b = a
            let h1ty = self.le_ty(&b, &a);
            let h1 = self
                .m
                .push_local("h✝", h1ty.clone(), None, BinderInfo::Default);
            let tb = self.mk_app_const(
                "Add.add",
                vec![Level::Zero],
                vec![
                    Expr::cnst("Nat".into(), vec![]),
                    Expr::cnst("instAddNat".into(), vec![]),
                    t.clone(),
                    b.clone(),
                ],
            );
            let e1ty = self.eq_nat(&tb, &a);
            let e1 = self
                .m
                .push_local("e✝", e1ty.clone(), None, BinderInfo::Default);
            let mut f1 = facts.to_vec();
            f1.extend(self.omega_facts(&h1ty, h1.clone()).0);
            f1.extend(self.omega_facts(&e1ty, e1.clone()).0);
            let r1 = self.omega_search(&f1, nes, &split2, depth + 1, pos);
            let l1 = r1.map(|p| self.m.mk_lam(&[h1.clone(), e1.clone()], p));
            self.m.pop_locals(2);
            let l1 = l1?;
            // a + 1 ≤ b and a - b = 0
            let a1 = self.nat_add1(&a);
            let h2ty = self.le_ty(&a1, &b);
            let h2 = self
                .m
                .push_local("h✝", h2ty.clone(), None, BinderInfo::Default);
            let zero = Expr::nat(lee_core::bignum::BigNat::from_u64(0));
            let e2ty = self.eq_nat(&t, &zero);
            let e2 = self
                .m
                .push_local("e✝", e2ty.clone(), None, BinderInfo::Default);
            let mut f2 = facts.to_vec();
            f2.extend(self.omega_facts(&h2ty, h2.clone()).0);
            f2.extend(self.omega_facts(&e2ty, e2.clone()).0);
            let r2 = self.omega_search(&f2, nes, &split2, depth + 1, pos);
            let l2 = r2.map(|p| self.m.mk_lam(&[h2.clone(), e2.clone()], p));
            self.m.pop_locals(2);
            let l2 = l2?;
            return Ok(self.mk_app_const("Omega.sub_split", vec![], vec![a, b, fls, l1, l2]));
        }
        if let Some(((a, b, p), rest)) = nes.split_first() {
            let branch = |s: &mut Self, l: &Expr, r: &Expr| -> EResult<Expr> {
                let hty = s.le_ty(l, r);
                let h = s.m.push_local("h✝", hty, None, BinderInfo::Default);
                let mut f = facts.to_vec();
                f.push((l.clone(), r.clone(), h.clone()));
                let res = s.omega_search(&f, rest, split, depth + 1, pos);
                let lam = res.map(|p| s.m.mk_lam(std::slice::from_ref(&h), p));
                s.m.pop_locals(1);
                lam
            };
            let a1 = self.nat_add1(a);
            let b1 = self.nat_add1(b);
            let l1 = branch(self, &a1, b)?;
            let l2 = branch(self, &b1, a)?;
            return Ok(self.mk_app_const(
                "Omega.ne_split",
                vec![],
                vec![a.clone(), b.clone(), p.clone(), fls, l1, l2],
            ));
        }
        // Variables the inequalities pin to one value (`1 ≤ a % 2 ≤ 1`)
        // become equations, and equality elimination runs again: `a = 2 * b`
        // with `a % 2 = 1` then has no solution.
        if !self.omega_pinning {
            let rows = self.omega_rows.clone();
            let n = atoms.len();
            if let Some(w) = fm_witness(&rows, n) {
                let mut pins = Vec::new();
                for j in 0..n {
                    let (p, q) = w[j];
                    if q != 1 || p < 0 || nat_lit(&atoms[j]).is_some() {
                        continue;
                    }
                    let infeasible = |extra: Vec<i128>| {
                        let mut cons: Vec<(Vec<i128>, Vec<i128>)> =
                            rows.iter().map(|d| (d.clone(), vec![])).collect();
                        cons.push((extra, vec![]));
                        fourier_motzkin(cons, n).is_some()
                    };
                    // x ≥ p + 1: p + 1 - x ≤ 0; x ≤ p - 1: x - p + 1 ≤ 0
                    let mut up = vec![0i128; n + 1];
                    up[0] = p + 1;
                    up[j + 1] = -1;
                    let mut down = vec![0i128; n + 1];
                    down[0] = 1 - p;
                    down[j + 1] = 1;
                    if infeasible(up) && (p == 0 || infeasible(down)) {
                        pins.push((atoms[j].clone(), p as u64));
                    }
                }
                if !pins.is_empty() {
                    self.omega_pinning = true;
                    let mut fs = facts.to_vec();
                    let mut ok = true;
                    for (x, v) in pins {
                        let c = Expr::nat(lee_core::bignum::BigNat::from_u64(v));
                        let r1 = self.omega_le(facts, &x, &c, pos);
                        let r2 = self.omega_le(facts, &c, &x, pos);
                        match (r1, r2) {
                            (Ok(p1), Ok(p2)) => {
                                fs.push((x.clone(), c.clone(), p1));
                                fs.push((c, x, p2));
                            }
                            _ => ok = false,
                        }
                    }
                    self.omega_pinning = false;
                    self.omega_rows = rows.clone();
                    if ok {
                        if let Some(p) = self.omega_elim(&fs) {
                            return Ok(p);
                        }
                    }
                }
            }
        }
        // A remainder `x % k` with a few possible values (`2 ≤ p % 4 ≤ 3`):
        // split off its smallest value, so that pinning and equality
        // elimination see it fixed (leemath #18). Before branch and bound,
        // which may spend the depth on unbounded quotients.
        if self.st.env.get("Omega.le_split").is_some() {
            let rows = self.omega_rows.clone();
            let n = atoms.len();
            let infeasible = |extra: Vec<i128>| {
                let mut cons: Vec<(Vec<i128>, Vec<i128>)> =
                    rows.iter().map(|d| (d.clone(), vec![])).collect();
                cons.push((extra, vec![]));
                fourier_motzkin(cons, n).is_some()
            };
            let is_mod = |a: &Expr| {
                let (h, _) = a.unfold_apps();
                matches!(
                    h.const_name().map(|n| &**n),
                    Some("HMod.hMod" | "Mod.mod" | "Nat.mod")
                )
            };
            let mut pick: Option<(usize, i128)> = None;
            for j in 0..n {
                if !is_mod(&atoms[j]) {
                    continue;
                }
                // x ≤ v: x - v ≤ 0; x ≥ v + 1: v + 1 - x ≤ 0
                let le = |v: i128| {
                    let mut r = vec![0i128; n + 1];
                    r[0] = -v;
                    r[j + 1] = 1;
                    r
                };
                let ge = |v: i128| {
                    let mut r = vec![0i128; n + 1];
                    r[0] = v;
                    r[j + 1] = -1;
                    r
                };
                let Some(hi) = (0..8).find(|&v| infeasible(ge(v + 1))) else {
                    continue;
                };
                let Some(lo) = (0..=hi).find(|&v| !infeasible(le(v))) else {
                    continue;
                };
                if lo < hi {
                    pick = Some((j, lo));
                    break;
                }
            }
            if let Some((j, lo)) = pick {
                let a = atoms[j].clone();
                let lit = |k: u64| Expr::nat(lee_core::bignum::BigNat::from_u64(k));
                let branch = |s: &mut Self, l: &Expr, r: &Expr| -> EResult<Expr> {
                    let hty = s.le_ty(l, r);
                    let h = s.m.push_local("h✝", hty, None, BinderInfo::Default);
                    let mut fs = facts.to_vec();
                    fs.push((l.clone(), r.clone(), h.clone()));
                    let res = s.omega_search(&fs, nes, split, depth + 1, pos);
                    let lam = res.map(|p| s.m.mk_lam(std::slice::from_ref(&h), p));
                    s.m.pop_locals(1);
                    lam
                };
                let mk = self.m.mark();
                let r = (|| -> EResult<Expr> {
                    let l1 = branch(self, &a, &lit(lo as u64))?;
                    let f1 = self.nat_add1(&lit(lo as u64));
                    let l2 = branch(self, &f1, &a)?;
                    Ok(self.mk_app_const(
                        "Omega.le_split",
                        vec![],
                        vec![a.clone(), lit(lo as u64), fls.clone(), l1, l2],
                    ))
                })();
                match r {
                    Ok(p) => return Ok(p),
                    Err(_) => {
                        self.m.rollback(mk);
                        self.omega_rows = rows.clone();
                    }
                }
            }
        }
        // Branch and bound: the rational relaxation has a solution; split
        // on a variable whose value there is not an integer.
        if self.st.env.get("Omega.le_split").is_some() {
            let rows = self.omega_rows.clone();
            if let Some(w) = fm_witness(&rows, atoms.len()) {
                // A fractional variable, bounded above if there is one:
                // splitting an unbounded one (a quotient `x / k` with `x`
                // free) need never end.
                let frac: Vec<usize> = (0..w.len())
                    .filter(|&j| w[j].1 != 1 && w[j].0 % w[j].1 != 0)
                    .collect();
                let pick = frac
                    .iter()
                    .copied()
                    .find(|&j| fm_bounded(&rows, atoms.len(), j))
                    .or(frac.first().copied());
                if let Some(j) = pick {
                    let (p, q) = w[j];
                    let f = p.div_euclid(q).max(0) as u64;
                    let a = atoms[j].clone();
                    let lit = |k: u64| Expr::nat(lee_core::bignum::BigNat::from_u64(k));
                    let branch = |s: &mut Self, l: &Expr, r: &Expr| -> EResult<Expr> {
                        let hty = s.le_ty(l, r);
                        let h = s.m.push_local("h✝", hty, None, BinderInfo::Default);
                        let mut fs = facts.to_vec();
                        fs.push((l.clone(), r.clone(), h.clone()));
                        let res = s.omega_search(&fs, nes, split, depth + 1, pos);
                        let lam = res.map(|p| s.m.mk_lam(std::slice::from_ref(&h), p));
                        s.m.pop_locals(1);
                        lam
                    };
                    let l1 = branch(self, &a, &lit(f))?;
                    let f1 = self.nat_add1(&lit(f));
                    let l2 = branch(self, &f1, &a)?;
                    return Ok(self.mk_app_const(
                        "Omega.le_split",
                        vec![],
                        vec![a, lit(f), fls, l1, l2],
                    ));
                }
            }
        }
        err(
            pos,
            "`omega` could not prove the goal from the linear facts in the context",
        )
    }

    /// The sum of `k ×` each fact `l ≤ r`: its two sides, their reflected
    /// terms and the proof.
    #[allow(clippy::type_complexity)]
    fn omega_sum(
        &mut self,
        items: Vec<(Expr, Expr, Expr, Expr, Expr, i128)>,
    ) -> (Expr, Expr, Expr, Expr, Expr) {
        // The combination, as a proof and as reflected terms.
        let mut acc: Option<(Expr, Expr, Expr, Expr, Expr)> = None; // L, R, tL, tR, proof
        for (l, r, tl, tr, p, k) in items {
            let item = if k == 1 {
                (l, r, tl, tr, p)
            } else {
                let kk = Expr::nat(lee_core::bignum::BigNat::from_u64(k as u64));
                let mul = |s: &Self, x: &Expr| {
                    s.mk_app_const(
                        "Mul.mul",
                        vec![Level::Zero],
                        vec![
                            Expr::cnst("Nat".into(), vec![]),
                            Expr::cnst("instMulNat".into(), vec![]),
                            kk.clone(),
                            x.clone(),
                        ],
                    )
                };
                let pf = self.mk_app_const(
                    "Nat.mul_le_mul_left",
                    vec![],
                    vec![l.clone(), r.clone(), kk.clone(), p],
                );
                let tm = |t: Expr| {
                    Expr::apps(Expr::cnst("Omega.Term.mul".into(), vec![]), [kk.clone(), t])
                };
                (mul(self, &l), mul(self, &r), tm(tl), tm(tr), pf)
            };
            acc = Some(match acc {
                None => item,
                Some((l0, r0, tl0, tr0, p0)) => {
                    let add = |s: &Self, a: &Expr, b: &Expr| {
                        s.mk_app_const(
                            "Add.add",
                            vec![Level::Zero],
                            vec![
                                Expr::cnst("Nat".into(), vec![]),
                                Expr::cnst("instAddNat".into(), vec![]),
                                a.clone(),
                                b.clone(),
                            ],
                        )
                    };
                    let pf = self.mk_app_const(
                        "Nat.add_le_add",
                        vec![],
                        vec![
                            l0.clone(),
                            r0.clone(),
                            item.0.clone(),
                            item.1.clone(),
                            p0,
                            item.4,
                        ],
                    );
                    let tadd = |a: Expr, b: Expr| {
                        Expr::apps(Expr::cnst("Omega.Term.add".into(), vec![]), [a, b])
                    };
                    (
                        add(self, &l0, &item.0),
                        add(self, &r0, &item.1),
                        tadd(tl0, item.2),
                        tadd(tr0, item.3),
                        pf,
                    )
                }
            });
        }
        acc.expect("a certificate uses some fact")
    }

    /// A proof of `False` from the facts, by a nonnegative combination
    /// whose two sides differ coefficientwise (Fourier–Motzkin search).
    fn omega_fm(&mut self, facts: &[(Expr, Expr, Expr)], pos: Pos) -> (Option<Expr>, Vec<Expr>) {
        let mut atoms: Vec<Expr> = Vec::new();
        let mut rows: Vec<(Expr, Expr, Vec<i128>, Vec<i128>)> = Vec::new();
        for (l, r, _) in facts {
            let (l, r) = (self.m.instantiate(l), self.m.instantiate(r));
            // Atoms are the same when definitionally equal (`2 ^ n` and
            // `2 ^ (n + 0)`); only terms with the same head are compared.
            let mut same = |a: &Expr, b: &Expr| self.omega_same(a, b, pos);
            let (tl, pl) = omega_reify(&l, &mut atoms, &mut same);
            let (tr, pr) = omega_reify(&r, &mut atoms, &mut same);
            rows.push((tl, tr, pl, pr));
        }
        let n = atoms.len();
        let mut cons: Vec<(Vec<i128>, Vec<i128>)> = Vec::new();
        for (i, (_, _, pl, pr)) in rows.iter().enumerate() {
            let mut d = vec![0i128; n + 1];
            for (k, v) in pl.iter().enumerate() {
                d[k] += v;
            }
            for (k, v) in pr.iter().enumerate() {
                d[k] -= v;
            }
            let mut lam = vec![0i128; rows.len()];
            lam[i] = 1;
            cons.push((d, lam));
        }
        self.omega_rows = cons.iter().map(|c| c.0.clone()).collect();
        let Some(lam) = fourier_motzkin(cons, n) else {
            return (None, atoms);
        };
        let items: Vec<_> = lam
            .iter()
            .enumerate()
            .filter(|(_, k)| **k != 0)
            .map(|(i, k)| {
                let (l, r, p) = facts[i].clone();
                (l, r, rows[i].0.clone(), rows[i].1.clone(), p, *k)
            })
            .collect();
        let (_, _, tl, tr, pf) = self.omega_sum(items);
        let nat = Expr::cnst("Nat".into(), vec![]);
        let mut ctx = Expr::app(
            Expr::cnst("List.nil".into(), vec![Level::Zero]),
            nat.clone(),
        );
        for a in atoms.iter().rev() {
            ctx = Expr::apps(
                Expr::cnst("List.cons".into(), vec![Level::Zero]),
                [nat.clone(), a.clone(), ctx],
            );
        }
        let bool_ = Expr::cnst("Bool".into(), vec![]);
        let refl = self.mk_app_const(
            "Eq.refl",
            vec![Level::succ(Level::Zero)],
            vec![bool_, Expr::cnst("Bool.true".into(), vec![])],
        );
        (
            Some(self.mk_app_const("Omega.contra", vec![], vec![ctx, tl, tr, refl, pf])),
            atoms,
        )
    }
}

/// `e` with `Nat` numerals in one form: `Nat.zero`, `Nat.succ k` and
/// `OfNat.ofNat Nat k _` become literals.
fn lit_norm(e: &Expr) -> Expr {
    match e.kind() {
        Kind::App(..) => {
            let (h, args) = e.unfold_apps();
            let args: Vec<Expr> = args.iter().map(lit_norm).collect();
            match (h.const_name().map(|n| &**n), args.len()) {
                (Some("Nat.succ"), 1) => {
                    if let Kind::Nat(n) = args[0].kind() {
                        if let Some(k) = n.to_u64().and_then(|k| k.checked_add(1)) {
                            return Expr::nat(lee_core::bignum::BigNat::from_u64(k));
                        }
                    }
                }
                (Some("OfNat.ofNat"), 3)
                    if args[0].const_name().map(|n| &**n) == Some("Nat")
                        && matches!(args[1].kind(), Kind::Nat(_)) =>
                {
                    return args[1].clone();
                }
                _ => {}
            }
            Expr::apps(lit_norm(&h), args)
        }
        Kind::Const(n, _) if &**n == "Nat.zero" => Expr::nat(lee_core::bignum::BigNat::from_u64(0)),
        _ => e.clone(),
    }
}

fn nat_lit(e: &Expr) -> Option<u64> {
    match e.kind() {
        Kind::Nat(n) => n.to_u64(),
        _ => {
            let (h, args) = e.unfold_apps();
            if h.const_name().map(|n| &**n) == Some("OfNat.ofNat") && args.len() == 3 {
                if let Kind::Nat(n) = args[1].kind() {
                    return n.to_u64();
                }
            }
            if h.const_name().map(|n| &**n) == Some("Nat.zero") && args.is_empty() {
                return Some(0);
            }
            None
        }
    }
}

/// A Nat term as a `Ring.Term`: `+`, `*`, `succ`, numerals and `^` by a
/// small numeral are structure; anything else is an atom.
fn ring_reify(e: &Expr, atoms: &mut Vec<Expr>, same: Same) -> Expr {
    let c = |n: &str| Expr::cnst(n.into(), vec![]);
    let lit = |k: u64| Expr::nat(lee_core::bignum::BigNat::from_u64(k));
    if let Some(k) = nat_lit(e) {
        return Expr::app(c("Ring.Term.num"), lit(k));
    }
    let (h, args) = e.unfold_apps();
    let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
    let is_nat = |x: &Expr| x.const_name().map(|n| &**n) == Some("Nat");
    let bin = |k: &str, a: &Expr, b: &Expr, atoms: &mut Vec<Expr>, same: Same| {
        let ta = ring_reify(a, atoms, same);
        let tb = ring_reify(b, atoms, same);
        Expr::apps(c(k), [ta, tb])
    };
    match (name.as_str(), args.len()) {
        ("Add.add", 4) if is_nat(&args[0]) => {
            return bin("Ring.Term.add", &args[2], &args[3], atoms, same)
        }
        ("Nat.add", 2) => return bin("Ring.Term.add", &args[0], &args[1], atoms, same),
        ("Mul.mul", 4) if is_nat(&args[0]) => {
            return bin("Ring.Term.mul", &args[2], &args[3], atoms, same)
        }
        ("Nat.mul", 2) => return bin("Ring.Term.mul", &args[0], &args[1], atoms, same),
        ("Nat.succ", 1) => {
            let t = ring_reify(&args[0], atoms, same);
            return Expr::apps(
                c("Ring.Term.add"),
                [t, Expr::app(c("Ring.Term.num"), lit(1))],
            );
        }
        ("Pow.pow", 4) | ("HPow.hPow", 6) | ("Nat.pow", 2) => {
            let (b, k) = match args.len() {
                4 if is_nat(&args[0]) => (&args[2], &args[3]),
                2 => (&args[0], &args[1]),
                _ => (&args[0], &args[0]),
            };
            if !std::ptr::eq(b, k) {
                if let Some(k) = nat_lit(k).filter(|k| *k <= 64) {
                    let t = ring_reify(b, atoms, same);
                    return Expr::apps(c("Ring.Term.pow"), [t, lit(k)]);
                }
            }
        }
        _ => {}
    }
    let i = match atoms.iter().position(|a| same(a, e)) {
        Some(i) => i,
        None => {
            atoms.push(e.clone());
            atoms.len() - 1
        }
    };
    Expr::app(c("Ring.Term.var"), lit(i as u64))
}

/// An `Int` term as a `Ring.ITerm`.
fn int_ring_reify(e: &Expr, atoms: &mut Vec<Expr>, same: Same) -> Expr {
    let c = |n: &str| Expr::cnst(n.into(), vec![]);
    let lit = |k: u64| Expr::nat(lee_core::bignum::BigNat::from_u64(k));
    let (h, args) = e.unfold_apps();
    let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
    let is_int = |x: &Expr| x.const_name().map(|n| &**n) == Some("Int");
    let bin = |k: &str, a: &Expr, b: &Expr, atoms: &mut Vec<Expr>, same: Same| {
        let ta = int_ring_reify(a, atoms, same);
        let tb = int_ring_reify(b, atoms, same);
        Expr::apps(c(k), [ta, tb])
    };
    match (name.as_str(), args.len()) {
        ("Add.add", 4) if is_int(&args[0]) => {
            return bin("Ring.ITerm.add", &args[2], &args[3], atoms, same)
        }
        ("Int.add", 2) => return bin("Ring.ITerm.add", &args[0], &args[1], atoms, same),
        ("Mul.mul", 4) if is_int(&args[0]) => {
            return bin("Ring.ITerm.mul", &args[2], &args[3], atoms, same)
        }
        ("Int.mul", 2) => return bin("Ring.ITerm.mul", &args[0], &args[1], atoms, same),
        ("Sub.sub", 4) if is_int(&args[0]) => {
            return bin("Ring.ITerm.sub", &args[2], &args[3], atoms, same)
        }
        ("Int.sub", 2) => return bin("Ring.ITerm.sub", &args[0], &args[1], atoms, same),
        ("Neg.neg", 3) if is_int(&args[0]) => {
            let t = int_ring_reify(&args[2], atoms, same);
            return Expr::app(c("Ring.ITerm.neg"), t);
        }
        ("Int.neg", 1) => {
            let t = int_ring_reify(&args[0], atoms, same);
            return Expr::app(c("Ring.ITerm.neg"), t);
        }
        ("OfNat.ofNat", 3) if is_int(&args[0]) => {
            if let Some(k) = nat_lit(&args[1]) {
                return Expr::app(c("Ring.ITerm.num"), lit(k));
            }
        }
        ("Int.ofNat", 1) => {
            if let Some(k) = nat_lit(&args[0]) {
                return Expr::app(c("Ring.ITerm.num"), lit(k));
            }
        }
        ("NatCast.natCast", 3) if is_int(&args[0]) => {
            if let Some(k) = nat_lit(&args[2]) {
                return Expr::app(c("Ring.ITerm.num"), lit(k));
            }
        }
        _ => {}
    }
    let i = match atoms.iter().position(|a| same(a, e)) {
        Some(i) => i,
        None => {
            atoms.push(e.clone());
            atoms.len() - 1
        }
    };
    Expr::app(c("Ring.ITerm.var"), lit(i as u64))
}

/// The positive (`true`) or negative part of a reified `Ring.ITerm` as a
/// `Nat` expression, as `Ring.ITerm.part` and `Ring.Term.denote` compute
/// it: atom `i`'s parts are `Int.posPart` and `Int.negPart` of `atoms[i]`.
fn iterm_part_nat(t: &Expr, s: bool, atoms: &[Expr]) -> Expr {
    let c = |n: &str| Expr::cnst(n.into(), vec![]);
    let add = |x: Expr, y: Expr| Expr::apps(c("Nat.add"), [x, y]);
    let mul = |x: Expr, y: Expr| Expr::apps(c("Nat.mul"), [x, y]);
    let (h, args) = t.unfold_apps();
    let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
    match (name.as_str(), args.len()) {
        ("Ring.ITerm.num", 1) => {
            if s {
                args[0].clone()
            } else {
                Expr::nat(lee_core::bignum::BigNat::from_u64(0))
            }
        }
        ("Ring.ITerm.var", 1) => {
            let i = nat_lit(&args[0]).unwrap_or(0) as usize;
            let f = if s { "Int.posPart" } else { "Int.negPart" };
            Expr::app(c(f), atoms[i].clone())
        }
        ("Ring.ITerm.add", 2) => add(
            iterm_part_nat(&args[0], s, atoms),
            iterm_part_nat(&args[1], s, atoms),
        ),
        ("Ring.ITerm.mul", 2) => {
            let (ap, an) = (
                iterm_part_nat(&args[0], true, atoms),
                iterm_part_nat(&args[0], false, atoms),
            );
            let (bp, bn) = (
                iterm_part_nat(&args[1], true, atoms),
                iterm_part_nat(&args[1], false, atoms),
            );
            if s {
                add(mul(ap, bp), mul(an, bn))
            } else {
                add(mul(ap, bn), mul(an, bp))
            }
        }
        ("Ring.ITerm.neg", 1) => iterm_part_nat(&args[0], !s, atoms),
        ("Ring.ITerm.sub", 2) => {
            if s {
                add(
                    iterm_part_nat(&args[0], true, atoms),
                    iterm_part_nat(&args[1], false, atoms),
                )
            } else {
                add(
                    iterm_part_nat(&args[0], false, atoms),
                    iterm_part_nat(&args[1], true, atoms),
                )
            }
        }
        _ => t.clone(),
    }
}

/// The `Int` expression a reified `Ring.ITerm` denotes, with `Int.add`,
/// `Int.mul`, … and the atoms in place of `Ring.ITerm.var i`.
fn int_ring_rebuild(t: &Expr, atoms: &[Expr]) -> Expr {
    let (h, args) = t.unfold_apps();
    let c = |n: &str| Expr::cnst(n.into(), vec![]);
    let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
    let go = |a: &Expr| int_ring_rebuild(a, atoms);
    match (name.as_str(), args.len()) {
        ("Ring.ITerm.num", 1) => Expr::app(c("Int.ofNat"), args[0].clone()),
        ("Ring.ITerm.var", 1) => match nat_lit(&args[0]) {
            Some(i) if (i as usize) < atoms.len() => atoms[i as usize].clone(),
            _ => t.clone(),
        },
        ("Ring.ITerm.add", 2) => Expr::apps(c("Int.add"), [go(&args[0]), go(&args[1])]),
        ("Ring.ITerm.mul", 2) => Expr::apps(c("Int.mul"), [go(&args[0]), go(&args[1])]),
        ("Ring.ITerm.sub", 2) => Expr::apps(c("Int.sub"), [go(&args[0]), go(&args[1])]),
        ("Ring.ITerm.neg", 1) => Expr::app(c("Int.neg"), go(&args[0])),
        _ => t.clone(),
    }
}

/// `0 ≤ Σ c·m + k` (or `0 <`), as a nonnegative combination of the facts.
#[derive(Clone)]
struct LinRow {
    c: std::collections::BTreeMap<Vec<u64>, i128>,
    k: i128,
    strict: bool,
    combo: Vec<i128>,
}

fn lin_gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// Fourier–Motzkin elimination: a row `0 ≤ -k` with `k > 0`, or `0 < -k`
/// with `k ≥ 0`, if the rows imply one.
fn lin_fm(mut rows: Vec<LinRow>) -> Option<LinRow> {
    let contra = |r: &LinRow| r.c.is_empty() && (r.k < 0 || (r.k == 0 && r.strict));
    loop {
        if let Some(r) = rows.iter().find(|r| contra(r)) {
            return Some(r.clone());
        }
        // The variable with the fewest new rows.
        let mut vars: std::collections::BTreeMap<Vec<u64>, (usize, usize)> = Default::default();
        for r in &rows {
            for (m, v) in &r.c {
                let e = vars.entry(m.clone()).or_default();
                if *v > 0 {
                    e.0 += 1;
                } else {
                    e.1 += 1;
                }
            }
        }
        let (var, _) = vars.iter().min_by_key(|(_, (p, n))| p * n)?;
        let var = var.clone();
        let (with, mut rest): (Vec<LinRow>, Vec<LinRow>) =
            rows.into_iter().partition(|r| r.c.contains_key(&var));
        let (pos, neg): (Vec<&LinRow>, Vec<&LinRow>) = with.iter().partition(|r| r.c[&var] > 0);
        for p in &pos {
            for q in &neg {
                let (a, b) = (-q.c[&var], p.c[&var]);
                // a·p + b·q has no `var`.
                let comb = || -> Option<LinRow> {
                    let mut r = LinRow {
                        c: Default::default(),
                        k: a.checked_mul(p.k)?.checked_add(b.checked_mul(q.k)?)?,
                        strict: p.strict || q.strict,
                        combo: vec![0; p.combo.len()],
                    };
                    let mut keys: Vec<&Vec<u64>> = p.c.keys().chain(q.c.keys()).collect();
                    keys.sort();
                    keys.dedup();
                    for m in keys {
                        let v = a
                            .checked_mul(*p.c.get(m).unwrap_or(&0))?
                            .checked_add(b.checked_mul(*q.c.get(m).unwrap_or(&0))?)?;
                        if v != 0 {
                            r.c.insert(m.clone(), v);
                        }
                    }
                    for i in 0..r.combo.len() {
                        r.combo[i] = a
                            .checked_mul(p.combo[i])?
                            .checked_add(b.checked_mul(q.combo[i])?)?;
                    }
                    let mut g = r.k.abs();
                    for v in r.c.values().chain(r.combo.iter()) {
                        g = lin_gcd(g, *v);
                    }
                    if g > 1 {
                        r.k /= g;
                        for v in r.c.values_mut() {
                            *v /= g;
                        }
                        for v in r.combo.iter_mut() {
                            *v /= g;
                        }
                    }
                    Some(r)
                };
                if let Some(r) = comb() {
                    rest.push(r);
                }
            }
        }
        if rest.len() > 4000 || rest.iter().any(|r| r.combo.iter().any(|m| *m > (1 << 40))) {
            return None;
        }
        rows = rest;
    }
}

/// A `Ring.ITerm` (built by `comm_ring_reify`) as a polynomial: monomials
/// (sorted atom indices) to integer coefficients.
fn iterm_poly(t: &Expr) -> Option<std::collections::BTreeMap<Vec<u64>, i128>> {
    use std::collections::BTreeMap;
    type P = BTreeMap<Vec<u64>, i128>;
    fn add(a: &P, b: &P, s: i128) -> Option<P> {
        let mut r = a.clone();
        for (m, v) in b {
            let e = r.entry(m.clone()).or_insert(0);
            *e = e.checked_add(v.checked_mul(s)?)?;
        }
        r.retain(|_, v| *v != 0);
        Some(r)
    }
    let (h, args) = t.unfold_apps();
    let name = h.const_name().map(|n| n.to_string())?;
    match (name.as_str(), args.len()) {
        ("Ring.ITerm.num", 1) => {
            let k = nat_lit(&args[0])? as i128;
            let mut p = P::new();
            if k != 0 {
                p.insert(vec![], k);
            }
            Some(p)
        }
        ("Ring.ITerm.var", 1) => {
            let i = nat_lit(&args[0])?;
            let mut p = P::new();
            p.insert(vec![i], 1);
            Some(p)
        }
        ("Ring.ITerm.add", 2) => add(&iterm_poly(&args[0])?, &iterm_poly(&args[1])?, 1),
        ("Ring.ITerm.sub", 2) => add(&iterm_poly(&args[0])?, &iterm_poly(&args[1])?, -1),
        ("Ring.ITerm.neg", 1) => add(&P::new(), &iterm_poly(&args[0])?, -1),
        ("Ring.ITerm.mul", 2) => {
            let (a, b) = (iterm_poly(&args[0])?, iterm_poly(&args[1])?);
            let mut r = P::new();
            for (ma, va) in &a {
                for (mb, vb) in &b {
                    let mut m = ma.clone();
                    m.extend(mb.iter().copied());
                    m.sort();
                    let e = r.entry(m).or_insert(0);
                    *e = e.checked_add(va.checked_mul(*vb)?)?;
                }
            }
            r.retain(|_, v| *v != 0);
            Some(r)
        }
        _ => None,
    }
}

/// A term of a commutative ring `rty` as a `Ring.ITerm` over `atoms`.
fn comm_ring_reify(
    e: &Expr,
    rty: &Expr,
    opaque: &[Expr],
    atoms: &mut Vec<Expr>,
    same: Same,
) -> Expr {
    let c = |n: &str| Expr::cnst(n.into(), vec![]);
    if opaque.contains(e) {
        let i = match atoms.iter().position(|a| same(a, e)) {
            Some(i) => i,
            None => {
                atoms.push(e.clone());
                atoms.len() - 1
            }
        };
        return Expr::app(
            c("Ring.ITerm.var"),
            Expr::nat(lee_core::bignum::BigNat::from_u64(i as u64)),
        );
    }
    let lit = |k: u64| Expr::nat(lee_core::bignum::BigNat::from_u64(k));
    let (h, args) = e.unfold_apps();
    let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
    let here = |x: &Expr| x == rty;
    let bin = |k: &str, a: &Expr, b: &Expr, atoms: &mut Vec<Expr>, same: Same| {
        let ta = comm_ring_reify(a, rty, opaque, atoms, same);
        let tb = comm_ring_reify(b, rty, opaque, atoms, same);
        Expr::apps(c(k), [ta, tb])
    };
    match (name.as_str(), args.len()) {
        ("Add.add", 4) if here(&args[0]) => {
            return bin("Ring.ITerm.add", &args[2], &args[3], atoms, same)
        }
        ("Mul.mul", 4) if here(&args[0]) => {
            return bin("Ring.ITerm.mul", &args[2], &args[3], atoms, same)
        }
        ("Sub.sub", 4) if here(&args[0]) => {
            return bin("Ring.ITerm.sub", &args[2], &args[3], atoms, same)
        }
        ("Neg.neg", 3) if here(&args[0]) => {
            let t = comm_ring_reify(&args[2], rty, opaque, atoms, same);
            return Expr::app(c("Ring.ITerm.neg"), t);
        }
        ("OfNat.ofNat", 3) if here(&args[0]) => {
            if let Some(k) = nat_lit(&args[1]) {
                return Expr::app(c("Ring.ITerm.num"), lit(k));
            }
        }
        // `0` and `1` of the carrier's own (`npow_zero` leaves `One.one`);
        // callers list those that are not the cast numeral as `opaque`.
        ("Zero.zero", 2) if here(&args[0]) => return Expr::app(c("Ring.ITerm.num"), lit(0)),
        ("One.one", 2) if here(&args[0]) => return Expr::app(c("Ring.ITerm.num"), lit(1)),
        ("NatCast.natCast", 3) if here(&args[0]) => {
            if let Some(k) = nat_lit(&args[2]) {
                return Expr::app(c("Ring.ITerm.num"), lit(k));
            }
        }
        ("IntCast.intCast", 3) if here(&args[0]) => {
            let (ih, iargs) = args[2].unfold_apps();
            match (ih.const_name().map(|n| &**n), iargs.len()) {
                (Some("Int.ofNat"), 1) => {
                    if let Some(k) = nat_lit(&iargs[0]) {
                        return Expr::app(c("Ring.ITerm.num"), lit(k));
                    }
                }
                (Some("OfNat.ofNat"), 3) => {
                    if let Some(k) = nat_lit(&iargs[1]) {
                        return Expr::app(c("Ring.ITerm.num"), lit(k));
                    }
                }
                _ => {}
            }
        }
        _ => {}
    }
    let i = match atoms.iter().position(|a| same(a, e)) {
        Some(i) => i,
        None => {
            atoms.push(e.clone());
            atoms.len() - 1
        }
    };
    Expr::app(c("Ring.ITerm.var"), lit(i as u64))
}

/// The value of a closed `Nat` term built from numerals with `+ - * / %`
/// and `succ` (`(0 + 1) * (0 + 1 - 1)`).
fn nat_ground(e: &Expr) -> Option<u64> {
    if let Some(k) = nat_lit(e) {
        return Some(k);
    }
    let (h, args) = e.unfold_apps();
    let name = h.const_name()?;
    let is_nat = |x: &Expr| x.const_name().map(|n| &**n) == Some("Nat");
    let (op, a, b) = match (&**name, args.len()) {
        ("Nat.succ", 1) => return nat_ground(&args[0])?.checked_add(1),
        ("Add.add" | "Sub.sub" | "Mul.mul" | "Div.div" | "Mod.mod", 4) if is_nat(&args[0]) => {
            (name.to_string(), &args[2], &args[3])
        }
        ("HAdd.hAdd" | "HSub.hSub" | "HMul.hMul" | "HDiv.hDiv" | "HMod.hMod", 6)
            if is_nat(&args[0]) =>
        {
            (name.to_string(), &args[4], &args[5])
        }
        ("Nat.add" | "Nat.sub" | "Nat.mul" | "Nat.div" | "Nat.mod", 2) => {
            (name.to_string(), &args[0], &args[1])
        }
        _ => return None,
    };
    let (x, y) = (nat_ground(a)?, nat_ground(b)?);
    let op = op.rsplit('.').next().unwrap_or("").to_ascii_lowercase();
    match op.trim_start_matches('h') {
        "add" => x.checked_add(y),
        "sub" => Some(x.saturating_sub(y)),
        "mul" => x.checked_mul(y),
        "div" => Some(x.checked_div(y).unwrap_or(0)),
        "mod" => Some(if y == 0 { x } else { x % y }),
        _ => None,
    }
}

/// Two `Nat` terms and a proof relating them.
type OmegaFact = (Expr, Expr, Expr);

/// A Nat term as an `Omega.Term` and its coefficients (constant first).
type Same<'a> = &'a mut dyn FnMut(&Expr, &Expr) -> bool;

fn omega_reify(e: &Expr, atoms: &mut Vec<Expr>, same: Same) -> (Expr, Vec<i128>) {
    let c = |n: &str| Expr::cnst(n.into(), vec![]);
    let lit = |k: u64| Expr::nat(lee_core::bignum::BigNat::from_u64(k));
    let add = |(ta, pa): (Expr, Vec<i128>), (tb, pb): (Expr, Vec<i128>)| {
        let n = pa.len().max(pb.len());
        let mut p = vec![0; n];
        for (i, v) in pa.iter().enumerate() {
            p[i] += v;
        }
        for (i, v) in pb.iter().enumerate() {
            p[i] += v;
        }
        (Expr::apps(c("Omega.Term.add"), [ta, tb]), p)
    };
    // A closed term of numerals (`(0 + 1) * c` after `induction`): its
    // value, which the kernel computes.
    if let Some(k) = nat_ground(e).filter(|k| *k < (1u64 << 62)) {
        return (Expr::app(c("Omega.Term.num"), lit(k)), vec![k as i128]);
    }
    let (h, args) = e.unfold_apps();
    let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
    let is_nat = |x: &Expr| x.const_name().map(|n| &**n) == Some("Nat");
    match (name.as_str(), args.len()) {
        ("Add.add", 4) if is_nat(&args[0]) => {
            return add(
                omega_reify(&args[2], atoms, same),
                omega_reify(&args[3], atoms, same),
            );
        }
        ("Nat.add", 2) => {
            return add(
                omega_reify(&args[0], atoms, same),
                omega_reify(&args[1], atoms, same),
            )
        }
        ("Nat.succ", 1) => {
            return add(
                omega_reify(&args[0], atoms, same),
                (Expr::app(c("Omega.Term.num"), lit(1)), vec![1]),
            )
        }
        ("Mul.mul", 4) | ("Nat.mul", 2) if name == "Nat.mul" || is_nat(&args[0]) => {
            let (a, b) = if args.len() == 4 {
                (&args[2], &args[3])
            } else {
                (&args[0], &args[1])
            };
            // k · p, unless a coefficient would overflow (then an atom)
            let scale = |p: &[i128], k: u64| -> Option<Vec<i128>> {
                p.iter()
                    .map(|v| {
                        v.checked_mul(k as i128)
                            .filter(|w| w.abs() < (1i128 << 100))
                    })
                    .collect()
            };
            if let Some(k) = nat_ground(a).filter(|k| *k < (1u64 << 62)) {
                let n = atoms.len();
                let (t, p) = omega_reify(b, atoms, same);
                if let Some(p) = scale(&p, k) {
                    return (Expr::apps(c("Omega.Term.mul"), [lit(k), t]), p);
                }
                atoms.truncate(n);
            } else if let Some(k) = nat_ground(b).filter(|k| *k < (1u64 << 62)) {
                let n = atoms.len();
                let (t, p) = omega_reify(a, atoms, same);
                if let Some(p) = scale(&p, k) {
                    return (Expr::apps(c("Omega.Term.mulr"), [t, lit(k)]), p);
                }
                atoms.truncate(n);
            }
        }
        _ => {}
    }
    let i = match atoms.iter().position(|a| same(a, e)) {
        Some(i) => i,
        None => {
            atoms.push(e.clone());
            atoms.len() - 1
        }
    };
    let mut p = vec![0; i + 2];
    p[i + 1] = 1;
    (Expr::app(c("Omega.Term.var"), lit(i as u64)), p)
}

/// The steps the `rfl` after `rw` may take.
const RW_RFL_BUDGET: u64 = 200_000;

/// The steps `rw` may spend matching its pattern against one subterm.
const RW_MATCH_BUDGET: u64 = 200_000;

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// Nonnegative multipliers making every atom coefficient `≥ 0` and the
/// constant `≥ 1` (each row is `lhs - rhs` of a fact `lhs ≤ rhs`).
fn fourier_motzkin(mut cons: Vec<(Vec<i128>, Vec<i128>)>, n: usize) -> Option<Vec<i128>> {
    let done = |c: &(Vec<i128>, Vec<i128>)| c.0[0] >= 1 && c.0[1..].iter().all(|v| *v >= 0);
    let mut left: Vec<usize> = (1..=n).collect();
    while !left.is_empty() {
        if let Some(c) = cons.iter().find(|c| done(c)) {
            return Some(c.1.clone());
        }
        // The variable with the fewest new rows first.
        let cost = |j: usize| {
            let p = cons.iter().filter(|c| c.0[j] > 0).count();
            let m = cons.iter().filter(|c| c.0[j] < 0).count();
            p * m
        };
        let k = (0..left.len()).min_by_key(|&k| cost(left[k]))?;
        let j = left.remove(k);
        let (neg, keep): (Vec<_>, Vec<_>) = cons.into_iter().partition(|c| c.0[j] < 0);
        let pos: Vec<_> = keep.iter().filter(|c| c.0[j] > 0).cloned().collect();
        let mut next = keep;
        for nc in &neg {
            for pc in &pos {
                let (a, b) = (pc.0[j], -nc.0[j]);
                // a·x + b·y, or `None` on overflow (the row is dropped)
                let comb = |xs: &[i128], ys: &[i128]| -> Option<Vec<i128>> {
                    xs.iter()
                        .zip(ys)
                        .map(|(x, y)| a.checked_mul(*x)?.checked_add(b.checked_mul(*y)?))
                        .collect()
                };
                let (Some(mut d), Some(mut l)) = (comb(&nc.0, &pc.0), comb(&nc.1, &pc.1)) else {
                    continue;
                };
                let g = d.iter().chain(l.iter()).fold(0, |g, v| gcd(g, *v));
                if g > 1 {
                    d.iter_mut().for_each(|v| *v /= g);
                    l.iter_mut().for_each(|v| *v /= g);
                }
                // keep coefficients small enough to combine again
                if l.iter().chain(d.iter()).any(|v| v.abs() > (1i128 << 100)) {
                    continue;
                }
                // Implied by nonnegativity alone: useless.
                if d[0] <= 0 && d[1..].iter().all(|v| *v <= 0) {
                    continue;
                }
                if !next.iter().any(|c| c.0 == d) {
                    next.push((d, l));
                }
            }
        }
        if next.len() > 4000 {
            return None;
        }
        cons = next;
    }
    cons.into_iter().find(|c| done(c)).map(|c| c.1)
}

type Rat = (i128, i128);

fn rat(p: i128, q: i128) -> Option<Rat> {
    if q == 0 {
        return None;
    }
    let g = gcd(p, q).max(1);
    let (p, q) = (p / g, q / g);
    Some(if q < 0 { (-p, -q) } else { (p, q) })
}

/// A rational point with `xⱼ ≥ 0` satisfying every row `d₀ + Σ dⱼ xⱼ ≤ 0`
/// (Fourier–Motzkin, then back-substitution), preferring integers; `None`
/// when infeasible or too large.
/// Whether the rows bound variable `j` (from 0) above: `x_j ≥ 2^40` is
/// infeasible over the rationals.
fn fm_bounded(rows: &[Vec<i128>], n: usize, j: usize) -> bool {
    let mut cons: Vec<(Vec<i128>, Vec<i128>)> = rows.iter().map(|d| (d.clone(), vec![])).collect();
    let mut big = vec![0i128; n + 1];
    big[0] = 1 << 40;
    big[j + 1] = -1;
    cons.push((big, vec![]));
    fourier_motzkin(cons, n).is_some()
}

fn fm_witness(rows: &[Vec<i128>], n: usize) -> Option<Vec<Rat>> {
    let mut cur: Vec<Vec<i128>> = rows.to_vec();
    for j in 1..=n {
        let mut r = vec![0i128; n + 1];
        r[j] = -1;
        cur.push(r);
    }
    // Eliminate the variable with the fewest new rows first.
    let mut left: Vec<usize> = (1..=n).collect();
    let mut stages: Vec<(usize, Vec<Vec<i128>>)> = Vec::new();
    while !left.is_empty() {
        let cost = |j: usize| {
            let p = cur.iter().filter(|c| c[j] > 0).count();
            let m = cur.iter().filter(|c| c[j] < 0).count();
            p * m
        };
        let k = (0..left.len()).min_by_key(|&k| cost(left[k]))?;
        let j = left.remove(k);
        stages.push((j, cur.clone()));
        let (neg, keep): (Vec<_>, Vec<_>) = cur.into_iter().partition(|c| c[j] < 0);
        let pos: Vec<_> = keep.iter().filter(|c| c[j] > 0).cloned().collect();
        let mut next: Vec<Vec<i128>> = keep.into_iter().filter(|c| c[j] == 0).collect();
        for nc in &neg {
            for pc in &pos {
                let (a, b) = (pc[j], -nc[j]);
                let mut d = Vec::with_capacity(n + 1);
                for (x, y) in nc.iter().zip(pc) {
                    d.push(a.checked_mul(*x)?.checked_add(b.checked_mul(*y)?)?);
                }
                let g = d.iter().fold(0, |g, v| gcd(g, *v));
                if g > 1 {
                    d.iter_mut().for_each(|v| *v /= g);
                }
                // A row implied by nonnegativity alone adds nothing.
                if d[1..].iter().all(|v| *v <= 0) && d[0] <= 0 {
                    continue;
                }
                if !next.contains(&d) {
                    next.push(d);
                }
            }
        }
        if next.len() > 20000 {
            return None;
        }
        cur = next;
    }
    if cur.iter().any(|c| c[0] > 0) {
        return None;
    }
    let mut val: Vec<Rat> = vec![(0, 1); n + 1];
    let mut known = vec![false; n + 1];
    for (j, rows) in stages.iter().rev() {
        let j = *j;
        let (mut lo, mut hi): (Option<Rat>, Option<Rat>) = (None, None);
        for c in rows {
            if c[j] == 0 {
                continue;
            }
            // c0 + cj xj + Σ ck xk ≤ 0, the other variables already known
            let mut rest: Rat = (c[0], 1);
            for k in 1..=n {
                if k == j || c[k] == 0 {
                    continue;
                }
                if !known[k] {
                    return None;
                }
                let (p, q) = val[k];
                rest = rat(
                    rest.0
                        .checked_mul(q)?
                        .checked_add(c[k].checked_mul(p)?.checked_mul(rest.1)?)?,
                    rest.1.checked_mul(q)?,
                )?;
            }
            let b = rat(-rest.0, rest.1.checked_mul(c[j])?)?;
            let le = |x: Rat, y: Rat| match (x.0.checked_mul(y.1), y.0.checked_mul(x.1)) {
                (Some(l), Some(r)) => Some(l <= r),
                _ => None,
            };
            if c[j] > 0 {
                hi = Some(match hi {
                    Some(h) if le(h, b)? => h,
                    _ => b,
                });
            } else {
                lo = Some(match lo {
                    Some(l) if le(b, l)? => l,
                    _ => b,
                });
            }
        }
        let lo = lo.unwrap_or((0, 1));
        let ceil = lo.0.div_euclid(lo.1) + i128::from(lo.0.rem_euclid(lo.1) != 0);
        val[j] = match hi {
            Some(h) if ceil.checked_mul(h.1)? <= h.0 => (ceil, 1),
            _ => lo,
        };
        known[j] = true;
    }
    Some(val[1..].to_vec())
}

/// The first `ite c …` / `dite c …` in `e` outside binders: (dependent, c).
fn find_ite(e: &Expr) -> Option<(bool, Expr, Expr)> {
    let (h, args) = e.unfold_apps();
    if let Some(n) = h.const_name() {
        if (&**n == "ite" || &**n == "dite") && args.len() >= 5 && args[1].bvar_range() == 0 {
            // A condition inside the branches comes later.
            if let Some(r) = find_ite(&args[1]) {
                return Some(r);
            }
            return Some((&**n == "dite", args[1].clone(), args[2].clone()));
        }
    }
    match e.kind() {
        Kind::App(..) => {
            if let Some(r) = find_ite(&h) {
                return Some(r);
            }
            args.iter().find_map(find_ite)
        }
        _ => None,
    }
}

/// Why two terms of `cc` are equal: a hypothesis (its proof of
/// `terms[a] = terms[b]`), or congruence of two applications.
enum CcWhy {
    Hyp(Expr),
    Congr,
}

/// The state of `cc`: the terms, the applications among them (function
/// and argument), a union-find, and the merges in order.
#[derive(Default)]
struct Cc {
    terms: Vec<Expr>,
    app: Vec<Option<(usize, usize)>>,
    parent: Vec<usize>,
    edges: Vec<(usize, usize, CcWhy)>,
}

impl Cc {
    fn find(&mut self, i: usize) -> usize {
        let mut r = i;
        while self.parent[r] != r {
            r = self.parent[r];
        }
        self.parent[i] = r;
        r
    }

    fn merge(&mut self, a: usize, b: usize, why: CcWhy) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.parent[ra] = rb;
            self.edges.push((a, b, why));
        }
    }

    /// A path from `a` to `b` over the first `limit` merges: the edges,
    /// each with whether it is used from its first term to its second.
    fn path(&self, a: usize, b: usize, limit: usize) -> Option<Vec<(usize, bool)>> {
        let mut prev: Vec<Option<(usize, usize, bool)>> = vec![None; self.terms.len()];
        let mut seen = vec![false; self.terms.len()];
        let mut queue = std::collections::VecDeque::from([a]);
        seen[a] = true;
        while let Some(u) = queue.pop_front() {
            if u == b {
                let mut out = Vec::new();
                let mut v = b;
                while let Some((p, k, fwd)) = prev[v] {
                    out.push((k, fwd));
                    v = p;
                }
                out.reverse();
                return Some(out);
            }
            for (k, (x, y, _)) in self.edges[..limit].iter().enumerate() {
                for (from, to, fwd) in [(*x, *y, true), (*y, *x, false)] {
                    if from == u && !seen[to] {
                        seen[to] = true;
                        prev[to] = Some((u, k, fwd));
                        queue.push_back(to);
                    }
                }
            }
        }
        None
    }
}

impl<'a> Elab<'a> {
    /// `cc`: proves `l = r` from the equality hypotheses, closing them under
    /// application of functions with non-dependent types (`congr`).
    fn tac_cc(&mut self, g: &Goal, pos: Pos) -> EResult<()> {
        let gty = self.m.instantiate(&self.goal_ty(g));
        let (h, args) = gty.unfold_apps();
        if h.const_name().map(|n| &**n) != Some("Eq") || args.len() != 3 {
            return err(pos, "`cc` proves an equality");
        }
        let (l, r) = (args[1].clone(), args[2].clone());
        let mut cc = Cc::default();
        let mut hyps = Vec::new();
        for id in &g.live {
            let t = self.m.instantiate(&self.m.locals[id].ty.clone());
            let (h, a) = t.unfold_apps();
            if h.const_name().map(|n| &**n) == Some("Eq") && a.len() == 3 {
                hyps.push((a[1].clone(), a[2].clone(), Expr::fvar(*id)));
            }
        }
        let il = self.cc_add(&mut cc, &l, pos)?;
        let ir = self.cc_add(&mut cc, &r, pos)?;
        let mut hyp_idx = Vec::new();
        for (a, b, p) in &hyps {
            let ia = self.cc_add(&mut cc, a, pos)?;
            let ib = self.cc_add(&mut cc, b, pos)?;
            hyp_idx.push((ia, ib, p.clone()));
        }
        for (ia, ib, p) in hyp_idx {
            cc.merge(ia, ib, CcWhy::Hyp(p));
        }
        let apps: Vec<(usize, usize, usize)> = (0..cc.terms.len())
            .filter_map(|i| cc.app[i].map(|(f, x)| (i, f, x)))
            .collect();
        loop {
            let mut changed = false;
            for (n, &(i, fi, xi)) in apps.iter().enumerate() {
                for &(j, fj, xj) in &apps[n + 1..] {
                    if cc.find(i) != cc.find(j)
                        && cc.find(fi) == cc.find(fj)
                        && cc.find(xi) == cc.find(xj)
                    {
                        cc.merge(i, j, CcWhy::Congr);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        if cc.find(il) != cc.find(ir) {
            return err(pos, "`cc`: the hypotheses do not make the two sides equal");
        }
        let limit = cc.edges.len();
        let p = self.cc_explain(&cc, il, ir, limit, pos)?;
        self.close(g, &p, pos)
    }

    /// Registers `e` and, for an application of a function with a
    /// non-dependent type, its function and argument.
    fn cc_add(&mut self, cc: &mut Cc, e: &Expr, pos: Pos) -> EResult<usize> {
        if let Some(i) = cc.terms.iter().position(|t| t == e) {
            return Ok(i);
        }
        let mut app = None;
        if let Kind::App(f, x) = e.kind() {
            let fty = self.infer(f, pos)?;
            let fty = self.whnf(&fty, pos)?;
            if let Kind::Pi(_, _, body) = fty.kind() {
                if body.bvar_range() == 0 {
                    let fi = self.cc_add(cc, f, pos)?;
                    let xi = self.cc_add(cc, x, pos)?;
                    app = Some((fi, xi));
                }
            }
        }
        cc.terms.push(e.clone());
        cc.app.push(app);
        cc.parent.push(cc.terms.len() - 1);
        Ok(cc.terms.len() - 1)
    }

    /// The type of `e` and its universe level.
    fn cc_type(&mut self, e: &Expr, pos: Pos) -> EResult<(Expr, Level)> {
        let t = self.infer(e, pos)?;
        let t = self.m.instantiate(&t);
        let l = merr(pos, self.m.sort_level(&t))?;
        Ok((t, l))
    }

    /// A proof of `terms[a] = terms[b]` from the first `limit` merges.
    fn cc_explain(&mut self, cc: &Cc, a: usize, b: usize, limit: usize, pos: Pos) -> EResult<Expr> {
        let (ty, l) = self.cc_type(&cc.terms[a], pos)?;
        if a == b {
            return Ok(Expr::apps(
                Expr::cnst("Eq.refl".into(), vec![l]),
                [ty, cc.terms[a].clone()],
            ));
        }
        let Some(path) = cc.path(a, b, limit) else {
            return err(pos, "`cc`: internal error, no explanation");
        };
        let mut acc: Option<(usize, Expr)> = None;
        let mut cur = a;
        for (k, fwd) in path {
            let (x, y, _) = &cc.edges[k];
            let (from, to) = if fwd { (*x, *y) } else { (*y, *x) };
            debug_assert_eq!(from, cur);
            let mut p = self.cc_edge(cc, k, pos)?;
            if !fwd {
                p = Expr::apps(
                    Expr::cnst("Eq.symm".into(), vec![l.clone()]),
                    [ty.clone(), cc.terms[*x].clone(), cc.terms[*y].clone(), p],
                );
            }
            acc = Some(match acc {
                None => (to, p),
                Some((_, q)) => (
                    to,
                    Expr::apps(
                        Expr::cnst("Eq.trans".into(), vec![l.clone()]),
                        [
                            ty.clone(),
                            cc.terms[a].clone(),
                            cc.terms[from].clone(),
                            cc.terms[to].clone(),
                            q,
                            p,
                        ],
                    ),
                ),
            });
            cur = to;
        }
        Ok(acc.map(|(_, p)| p).expect("a non-empty path"))
    }

    /// A proof of `terms[x] = terms[y]` for the merge `k`.
    fn cc_edge(&mut self, cc: &Cc, k: usize, pos: Pos) -> EResult<Expr> {
        let (x, y, why) = &cc.edges[k];
        match why {
            CcWhy::Hyp(p) => Ok(p.clone()),
            CcWhy::Congr => {
                let ((f1, a1), (f2, a2)) = (cc.app[*x].unwrap(), cc.app[*y].unwrap());
                let pf = self.cc_explain(cc, f1, f2, k, pos)?;
                let pa = self.cc_explain(cc, a1, a2, k, pos)?;
                let (al, la) = self.cc_type(&cc.terms[a1], pos)?;
                let (be, lb) = self.cc_type(&cc.terms[*x], pos)?;
                Ok(Expr::apps(
                    Expr::cnst("congr".into(), vec![la, lb]),
                    [
                        al,
                        be,
                        cc.terms[f1].clone(),
                        cc.terms[f2].clone(),
                        cc.terms[a1].clone(),
                        cc.terms[a2].clone(),
                        pf,
                        pa,
                    ],
                ))
            }
        }
    }
}

/// The bits of a `Bits n` or `List Bool` value: each cons cell's index
/// (or element type), bit and tail, and the final `nil`.
type BvSpine = (Vec<(Expr, Expr, Expr)>, Expr);

/// A node of `bv_decide`'s DAG; children come before their parents.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum BvNode {
    /// An input or a cut point (an index into `BvRead::atoms`).
    Atom(usize),
    Const(bool),
    Not(u32),
    And(u32, u32),
    Or(u32, u32),
    Xor(u32, u32),
}

/// What `bv_decide` has read.
#[derive(Default)]
pub struct BvRead {
    /// Variable `i` of the bit expressions: its left and right terms (the
    /// same for an input) and, for a cut point, the hypothesis that they
    /// are equal.
    atoms: Vec<(Expr, Expr, Option<Expr>)>,
    index: HashMap<Expr, usize>,
    memo: HashMap<Expr, u32>,
    nodes: Vec<BvNode>,
    /// A term each node was read from.
    term: Vec<Expr>,
    hashcons: HashMap<BvNode, u32>,
    /// The classes of nodes proved equal: a node's variable and the
    /// hypothesis `term(node) = term(rep)` (`None` for the representative).
    class: HashMap<u32, (usize, Option<Expr>)>,
    /// Each class variable's representative.
    rep: HashMap<usize, u32>,
}

impl BvRead {
    /// Each node's values on 256 pseudo-random assignments of the inputs.
    fn simulate(&self) -> Vec<Vec<u64>> {
        let words = 4;
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let inputs: Vec<Vec<u64>> = (0..self.atoms.len())
            .map(|_| (0..words).map(|_| next()).collect())
            .collect();
        let mut val: Vec<Vec<u64>> = Vec::with_capacity(self.nodes.len());
        for n in &self.nodes {
            let v: Vec<u64> = (0..words)
                .map(|w| match n {
                    BvNode::Atom(i) => inputs[*i][w],
                    BvNode::Const(b) => {
                        if *b {
                            !0
                        } else {
                            0
                        }
                    }
                    BvNode::Not(x) => !val[*x as usize][w],
                    BvNode::And(x, y) => val[*x as usize][w] & val[*y as usize][w],
                    BvNode::Or(x, y) => val[*x as usize][w] | val[*y as usize][w],
                    BvNode::Xor(x, y) => val[*x as usize][w] ^ val[*y as usize][w],
                })
                .collect();
            val.push(v);
        }
        val
    }

    /// The expression of node `n`, the classes below it as variables; a
    /// class is cut at the first member met (`choice`), other members of
    /// it are expanded.
    fn cone(
        &self,
        n: u32,
        root: bool,
        choice: &mut HashMap<usize, u32>,
        expand: &std::collections::HashSet<usize>,
    ) -> BExp {
        if !root {
            if let Some((j, _)) = self.class.get(&n).filter(|(j, _)| !expand.contains(j)) {
                match choice.get(j) {
                    None => {
                        choice.insert(*j, n);
                        return BExp::Var(*j as u64);
                    }
                    Some(m) if *m == n => return BExp::Var(*j as u64),
                    _ => {}
                }
            }
        }
        let mut b = |x: u32| Box::new(self.cone(x, false, choice, expand));
        match self.nodes[n as usize] {
            BvNode::Atom(i) => BExp::Var(i as u64),
            BvNode::Const(c) => BExp::Const(c),
            BvNode::Not(x) => BExp::Not(b(x)),
            BvNode::And(x, y) => {
                let x = b(x);
                BExp::And(x, b(y))
            }
            BvNode::Or(x, y) => {
                let x = b(x);
                BExp::Or(x, b(y))
            }
            BvNode::Xor(x, y) => {
                let x = b(x);
                BExp::Xor(x, b(y))
            }
        }
    }

    /// Every node's value when the inputs take the values in `m`.
    fn eval(&self, m: &[bool]) -> Vec<bool> {
        let mut val: Vec<bool> = Vec::with_capacity(self.nodes.len());
        for n in &self.nodes {
            let v = match n {
                BvNode::Atom(i) => m.get(*i).copied().unwrap_or(false),
                BvNode::Const(b) => *b,
                BvNode::Not(x) => !val[*x as usize],
                BvNode::And(x, y) => val[*x as usize] && val[*y as usize],
                BvNode::Or(x, y) => val[*x as usize] || val[*y as usize],
                BvNode::Xor(x, y) => val[*x as usize] != val[*y as usize],
            };
            val.push(v);
        }
        val
    }

    /// The expression of node `n` over the inputs alone.
    fn cone_full(&self, n: u32) -> BExp {
        let b = |x: u32| Box::new(self.cone_full(x));
        match self.nodes[n as usize] {
            BvNode::Atom(i) => BExp::Var(i as u64),
            BvNode::Const(c) => BExp::Const(c),
            BvNode::Not(x) => BExp::Not(b(x)),
            BvNode::And(x, y) => BExp::And(b(x), b(y)),
            BvNode::Or(x, y) => BExp::Or(b(x), b(y)),
            BvNode::Xor(x, y) => BExp::Xor(b(x), b(y)),
        }
    }
}

/// A `Sat.BExp` as a term.
fn bexp_term(e: &BExp) -> Expr {
    let c = |n: &str| Expr::cnst(n.into(), vec![]);
    match e {
        BExp::Var(v) => Expr::app(
            c("Sat.BExp.var"),
            Expr::nat(lee_core::bignum::BigNat::from_u64(*v)),
        ),
        BExp::Const(b) => Expr::app(
            c("Sat.BExp.const"),
            c(if *b { "Bool.true" } else { "Bool.false" }),
        ),
        BExp::Not(x) => Expr::app(c("Sat.BExp.not"), bexp_term(x)),
        BExp::And(x, y) => Expr::apps(c("Sat.BExp.and"), [bexp_term(x), bexp_term(y)]),
        BExp::Or(x, y) => Expr::apps(c("Sat.BExp.or"), [bexp_term(x), bexp_term(y)]),
        BExp::Xor(x, y) => Expr::apps(c("Sat.BExp.xor"), [bexp_term(x), bexp_term(y)]),
    }
}

/// `Sat.BExp` as data (`bool_decide`).
#[derive(Clone, PartialEq)]
pub enum BExp {
    Var(u64),
    Const(bool),
    Not(Box<BExp>),
    And(Box<BExp>, Box<BExp>),
    Or(Box<BExp>, Box<BExp>),
    Xor(Box<BExp>, Box<BExp>),
}

impl BExp {
    fn vars(&self, out: &mut Vec<usize>) {
        match self {
            BExp::Var(v) => out.push(*v as usize),
            BExp::Const(_) => {}
            BExp::Not(x) => x.vars(out),
            BExp::And(x, y) | BExp::Or(x, y) | BExp::Xor(x, y) => {
                x.vars(out);
                y.vars(out);
            }
        }
    }

    fn rename(&self, ren: &HashMap<usize, u64>) -> BExp {
        let b = |x: &BExp| Box::new(x.rename(ren));
        match self {
            BExp::Var(v) => BExp::Var(ren[&(*v as usize)]),
            BExp::Const(c) => BExp::Const(*c),
            BExp::Not(x) => BExp::Not(b(x)),
            BExp::And(x, y) => BExp::And(b(x), b(y)),
            BExp::Or(x, y) => BExp::Or(b(x), b(y)),
            BExp::Xor(x, y) => BExp::Xor(b(x), b(y)),
        }
    }
}

impl BExp {
    /// `Sat.varBound`.
    fn var_bound(&self) -> u64 {
        match self {
            BExp::Var(v) => v + 1,
            BExp::Const(_) => 0,
            BExp::Not(e) => e.var_bound(),
            BExp::And(x, y) | BExp::Or(x, y) | BExp::Xor(x, y) => x.var_bound().max(y.var_bound()),
        }
    }
}

/// `Sat.enc`, literal for literal: (output literal, clauses, next variable).
fn enc(e: &BExp, k: u64) -> (i32, Vec<Vec<i32>>, u64) {
    let pos = |v: u64| v as i32 + 1;
    match e {
        BExp::Var(n) => (pos(*n), vec![], k),
        BExp::Const(b) => (pos(k), vec![vec![if *b { pos(k) } else { -pos(k) }]], k + 1),
        BExp::Not(e) => {
            let (l, cs, n) = enc(e, k);
            (-l, cs, n)
        }
        BExp::And(x, y) | BExp::Or(x, y) | BExp::Xor(x, y) => {
            let (l1, mut cs, n1) = enc(x, k);
            let (l2, cs2, n2) = enc(y, n1);
            cs.extend(cs2);
            let o = pos(n2);
            let gate = match e {
                BExp::And(..) => vec![vec![-o, l1], vec![-o, l2], vec![o, -l1, -l2]],
                BExp::Or(..) => vec![vec![o, -l1], vec![o, -l2], vec![-o, l1, l2]],
                _ => vec![
                    vec![-o, l1, l2],
                    vec![-o, -l1, -l2],
                    vec![o, -l1, l2],
                    vec![o, l1, -l2],
                ],
            };
            cs.extend(gate);
            (o, cs, n2 + 1)
        }
    }
}

/// `Sat.tseitin (Sat.varBound e) e` as clauses.
fn tseitin(e: &BExp) -> Vec<Vec<i32>> {
    let (l, mut cs, _) = enc(e, e.var_bound());
    cs.push(vec![-l]);
    cs
}

/// The atoms of an `smt` query.
#[derive(Default, Clone)]
struct SmtCtx {
    atoms: HashMap<Expr, String>,
    /// Name and whether it is a `Bool`.
    decls: Vec<(String, bool)>,
}

/// The free variables of `e`.
fn collect_fvars(e: &Expr, out: &mut std::collections::HashSet<u64>) {
    if !e.has_fvar() {
        return;
    }
    match e.kind() {
        Kind::FVar(i) => {
            out.insert(*i);
        }
        Kind::App(f, a) => {
            collect_fvars(f, out);
            collect_fvars(a, out);
        }
        Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => {
            collect_fvars(t, out);
            collect_fvars(b, out);
        }
        Kind::Let(_, t, v, b) => {
            collect_fvars(t, out);
            collect_fvars(v, out);
            collect_fvars(b, out);
        }
        Kind::Proj(_, _, x) => collect_fvars(x, out),
        _ => {}
    }
}

/// Products `a * b` over `Rat` in `e`, inner ones first, without repeats.
/// The products (and, over `Rat`, quotients and inverses) over `carrier`
/// in `e`, innermost first.
fn collect_products(e: &Expr, carrier: &Expr, rat: bool, out: &mut Vec<Expr>) {
    let (h, args) = e.unfold_apps();
    for a in &args {
        collect_products(a, carrier, rat, out);
    }
    if let Kind::App(..) = e.kind() {
    } else if let Kind::Lam(_, t, b) | Kind::Pi(_, t, b) = e.kind() {
        collect_products(t, carrier, rat, out);
        collect_products(b, carrier, rat, out);
        return;
    }
    let ok = match h.const_name().map(|n| &**n) {
        Some("HMul.hMul") => args.len() == 6,
        Some("Mul.mul") => args.len() == 4,
        Some("HDiv.hDiv") => rat && args.len() == 6,
        Some("Div.div") => rat && args.len() == 4,
        Some("Inv.inv") => rat && args.len() == 3,
        _ => false,
    };
    if ok && &args[0] == carrier && !out.contains(e) {
        out.push(e.clone());
    }
}

fn has_let(e: &Expr) -> bool {
    match e.kind() {
        Kind::Let(..) => true,
        Kind::App(f, a) => has_let(f) || has_let(a),
        Kind::Lam(_, d, b) | Kind::Pi(_, d, b) => has_let(d) || has_let(b),
        Kind::Proj(_, _, x) => has_let(x),
        _ => false,
    }
}

/// Every `let` substituted.
fn zeta_all(e: &Expr) -> Expr {
    if !has_let(e) {
        return e.clone();
    }
    match e.kind() {
        Kind::Let(_, _, v, b) => zeta_all(&b.instantiate1(&zeta_all(v))),
        Kind::App(f, a) => Expr::app(zeta_all(f), zeta_all(a)),
        Kind::Lam(bi, d, b) => Expr::lam(bi.clone(), zeta_all(d), zeta_all(b)),
        Kind::Pi(bi, d, b) => Expr::pi(bi.clone(), zeta_all(d), zeta_all(b)),
        Kind::Proj(s, i, x) => Expr::proj(s.clone(), *i, zeta_all(x)),
        _ => e.clone(),
    }
}

/// A step of a `conv` path.
#[derive(Clone)]
enum CStep {
    App(ast::ConvStep),
    Ext(String),
    Pat(ast::Expr),
}

/// A polynomial over atoms: exponents (trailing zeros dropped) to coefficients.
type FPoly = std::collections::BTreeMap<Vec<u32>, i128>;

fn fs_trim(p: FPoly) -> FPoly {
    let mut out = FPoly::new();
    for (mut m, c) in p {
        while m.last() == Some(&0) {
            m.pop();
        }
        if c != 0 {
            *out.entry(m).or_insert(0) += c;
        }
    }
    out.retain(|_, c| *c != 0);
    out
}

fn fs_const(c: i128) -> FPoly {
    fs_trim(FPoly::from([(vec![], c)]))
}

fn fs_var(i: usize) -> FPoly {
    let mut m = vec![0; i + 1];
    m[i] = 1;
    FPoly::from([(m, 1)])
}

fn fs_add(a: &FPoly, b: &FPoly) -> FPoly {
    let mut out = a.clone();
    for (m, c) in b {
        *out.entry(m.clone()).or_insert(0) += c;
    }
    fs_trim(out)
}

fn fs_neg(a: &FPoly) -> FPoly {
    a.iter().map(|(m, c)| (m.clone(), -c)).collect()
}

fn fs_mul(a: &FPoly, b: &FPoly) -> FPoly {
    let mut out = FPoly::new();
    for (ma, ca) in a {
        for (mb, cb) in b {
            let m: Vec<u32> = (0..ma.len().max(mb.len()))
                .map(|k| ma.get(k).copied().unwrap_or(0) + mb.get(k).copied().unwrap_or(0))
                .collect();
            *out.entry(m).or_insert(0) += ca * cb;
        }
    }
    fs_trim(out)
}

/// A `Rat` term as a polynomial, reading what `ring` reads; anything else
/// (`a⁻¹` included) is an atom.
fn fs_reify(e: &Expr, rty: &Expr, atoms: &mut Vec<Expr>, same: Same) -> FPoly {
    let (h, args) = e.unfold_apps();
    let name = h.const_name().map(|n| n.to_string()).unwrap_or_default();
    let here = |x: &Expr| x == rty;
    match (name.as_str(), args.len()) {
        ("Add.add", 4) if here(&args[0]) => {
            let a = fs_reify(&args[2], rty, atoms, same);
            let b = fs_reify(&args[3], rty, atoms, same);
            return fs_add(&a, &b);
        }
        ("Mul.mul", 4) if here(&args[0]) => {
            let a = fs_reify(&args[2], rty, atoms, same);
            let b = fs_reify(&args[3], rty, atoms, same);
            return fs_mul(&a, &b);
        }
        ("Sub.sub", 4) if here(&args[0]) => {
            let a = fs_reify(&args[2], rty, atoms, same);
            let b = fs_reify(&args[3], rty, atoms, same);
            return fs_add(&a, &fs_neg(&b));
        }
        ("Neg.neg", 3) if here(&args[0]) => {
            let a = fs_reify(&args[2], rty, atoms, same);
            return fs_neg(&a);
        }
        ("OfNat.ofNat", 3) if here(&args[0]) => {
            if let Some(k) = nat_lit(&args[1]) {
                return fs_const(k as i128);
            }
        }
        ("NatCast.natCast", 3) if here(&args[0]) => {
            if let Some(k) = nat_lit(&args[2]) {
                return fs_const(k as i128);
            }
        }
        _ => {}
    }
    let i = match atoms.iter().position(|a| same(a, e)) {
        Some(i) => i,
        None => {
            atoms.push(e.clone());
            atoms.len() - 1
        }
    };
    fs_var(i)
}

fn fs_is_div(e: &Expr, rty: &Expr) -> Option<(Expr, Expr)> {
    let (h, args) = e.unfold_apps();
    match (h.const_name().map(|n| &**n), args.len()) {
        (Some("Div.div"), 4) if &args[0] == rty => Some((args[2].clone(), args[3].clone())),
        (Some("HDiv.hDiv"), 6) if &args[0] == rty && &args[1] == rty && &args[2] == rty => {
            Some((args[4].clone(), args[5].clone()))
        }
        _ => None,
    }
}

fn fs_has_div(e: &Expr, rty: &Expr) -> bool {
    if fs_is_div(e, rty).is_some() {
        return true;
    }
    let (h, args) = e.unfold_apps();
    !args.is_empty() && (fs_has_div(&h, rty) || args.iter().any(|a| fs_has_div(a, rty)))
}

/// Every `a / b` over `rty` as `a * b⁻¹`.
fn fs_undiv(e: &Expr, rty: &Expr, mk: &dyn Fn(Expr, Expr) -> Expr) -> Expr {
    if let Some((a, b)) = fs_is_div(e, rty) {
        return mk(fs_undiv(&a, rty, mk), fs_undiv(&b, rty, mk));
    }
    let (h, args) = e.unfold_apps();
    if args.is_empty() {
        return e.clone();
    }
    Expr::apps(
        fs_undiv(&h, rty, mk),
        args.iter()
            .map(|a| fs_undiv(a, rty, mk))
            .collect::<Vec<_>>(),
    )
}

/// Every inherited accessor applied in `e` (`D.inv α inst x`) unfolded to
/// the parent's (`C.inv α (D.toC α inst) x`).
fn unfold_inherited(st: &crate::State, e: &Expr) -> Expr {
    match e.kind() {
        Kind::App(..) | Kind::Const(..) => {
            let (h, args) = e.unfold_apps();
            let args: Vec<Expr> = args.iter().map(|a| unfold_inherited(st, a)).collect();
            if let Kind::Const(n, ls) = h.kind() {
                if st.inherited_acc.contains(n) {
                    if let Some(d) = st.env.get(n) {
                        if let Some(v) = d.value() {
                            let v = v.instantiate_levels(&d.lparams, ls);
                            return head_beta(&Expr::apps(v, args));
                        }
                    }
                }
            }
            if args.is_empty() {
                return e.clone();
            }
            Expr::apps(unfold_inherited(st, &h), args)
        }
        Kind::Lam(b, t, body) => Expr::lam(
            b.clone(),
            unfold_inherited(st, t),
            unfold_inherited(st, body),
        ),
        Kind::Pi(b, t, body) => Expr::pi(
            b.clone(),
            unfold_inherited(st, t),
            unfold_inherited(st, body),
        ),
        _ => e.clone(),
    }
}

/// `e` with every binder named `_`: alpha-equivalent terms become equal.
fn erase_binder_names(e: &Expr) -> Expr {
    let b0 = |b: &lee_core::expr::Binder| lee_core::expr::Binder {
        name: "_".into(),
        ..b.clone()
    };
    match e.kind() {
        Kind::App(f, a) => Expr::app(erase_binder_names(f), erase_binder_names(a)),
        Kind::Lam(b, t, body) => Expr::lam(b0(b), erase_binder_names(t), erase_binder_names(body)),
        Kind::Pi(b, t, body) => Expr::pi(b0(b), erase_binder_names(t), erase_binder_names(body)),
        Kind::Proj(sn, i, x) => Expr::proj(sn.clone(), *i, erase_binder_names(x)),
        _ => e.clone(),
    }
}

/// `e` with every occurrence of `from` replaced by `to`.
fn replace_expr(e: &Expr, from: &Expr, to: &Expr) -> Expr {
    if e == from {
        return to.clone();
    }
    match e.kind() {
        Kind::App(f, a) => Expr::app(replace_expr(f, from, to), replace_expr(a, from, to)),
        Kind::Lam(b, t, body) => Expr::lam(
            b.clone(),
            replace_expr(t, from, to),
            replace_expr(body, from, to),
        ),
        Kind::Pi(b, t, body) => Expr::pi(
            b.clone(),
            replace_expr(t, from, to),
            replace_expr(body, from, to),
        ),
        Kind::Proj(sn, i, x) => Expr::proj(sn.clone(), *i, replace_expr(x, from, to)),
        _ => e.clone(),
    }
}
