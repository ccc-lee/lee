//! IR optimizations for the native backend (`lee dump --ir`):
//!
//! - substitution of atoms bound by `let`, and of globals that are another
//!   global's alias (the instance of a one-method class is the method);
//! - inlining of small non-recursive globals (class methods are projections
//!   of instance records, instances are constructors), with beta reduction
//!   and `case` of a known constructor, so `Add.add _ instAddNat x y`
//!   becomes `Nat.add x y`;
//! - specialization of recursive higher-order functions to a known
//!   function argument that the recursion passes along unchanged
//!   (`List.map f`, `List.foldl f`): a copy of the function with the
//!   argument substituted, its free variables as extra parameters, so the
//!   calls inside are direct.
//!
//! - world passing: a function returning an `IO` action (its results are
//!   `IO.bind …`, `IO.pure …`, or calls of such functions) gets the world
//!   as one more parameter (`raise_io`), so after inlining `IO.bind` a
//!   loop's recursive call is a saturated call in tail position, which
//!   the backend turns into a jump: an `IO` loop runs in constant stack
//!   (leeos ran out of kernel stack without it).
//!
//! - common subexpressions (`cse`): a call of a global on atoms that was
//!   already computed where it is in scope is not computed again, and the
//!   same call twice among one node's arguments (`.node (make n) n (make n)`)
//!   is computed once (Lean's compiler does the same). Calls that run an
//!   effect take a world token, a different one each time, so they never
//!   repeat.
//!
//! - closed terms (`extract_closed`): a call or constructor whose
//!   arguments are all literals and globals becomes a constant of its own,
//!   which the backend computes on first use and keeps (as Lean's
//!   `extractClosed`), so `sum (make 20)` in a loop runs once.
//!
//! Evaluation is strict and arguments may be effects (`IO` passes a world
//! token), so an argument that is not an atom is bound by a `let` (it runs
//! once, where the call would have run it), never copied.

use crate::erase::{Ir, Var};
use lee_core::Name;
use std::collections::{HashMap, HashSet};

/// Size limit (IR nodes) of a function body that is inlined.
const INLINE_SIZE: usize = 12;
/// At most this many specialized copies per program.
const MAX_SPECS: usize = 500;

pub struct Opt {
    pub defs: HashMap<Name, Ir>,
    /// Primitives: never inlined or specialized.
    prims: HashSet<Name>,
    fresh: Var,
    specs: HashMap<String, Name>,
    /// Definitions added by specialization, in order.
    pub added: Vec<Name>,
    recursive: HashMap<Name, bool>,
    /// Arities of primitives (with the world for `IO` ones).
    pub prim_arity: HashMap<Name, usize>,
    /// Put in the names of the globals this run adds (`._specTN`,
    /// `._cTN`), so that separate runs never reuse a name.
    pub tag: String,
}

fn size(ir: &Ir) -> usize {
    match ir {
        Ir::Lam(_, b) => 1 + size(b),
        Ir::App(f, a) => 1 + size(f) + a.iter().map(size).sum::<usize>(),
        Ir::Let(_, v, b) => 1 + size(v) + size(b),
        Ir::Ctor(_, fs) => 1 + fs.iter().map(size).sum::<usize>(),
        Ir::Case(s, arms) => 1 + size(s) + arms.iter().map(|(_, b)| size(b)).sum::<usize>(),
        _ => 1,
    }
}

fn max_var(ir: &Ir) -> Var {
    match ir {
        Ir::Var(v) => *v,
        Ir::Lam(ps, b) => ps.iter().copied().max().unwrap_or(0).max(max_var(b)),
        Ir::App(f, a) => a.iter().map(max_var).max().unwrap_or(0).max(max_var(f)),
        Ir::Let(v, x, b) => (*v).max(max_var(x)).max(max_var(b)),
        Ir::Ctor(_, fs) => fs.iter().map(max_var).max().unwrap_or(0),
        Ir::Case(s, arms) => arms
            .iter()
            .map(|(fs, b)| fs.iter().copied().max().unwrap_or(0).max(max_var(b)))
            .max()
            .unwrap_or(0)
            .max(max_var(s)),
        _ => 0,
    }
}

fn mentions_global(ir: &Ir, n: &Name) -> bool {
    match ir {
        Ir::Global(g) => g == n,
        Ir::Lam(_, b) => mentions_global(b, n),
        Ir::App(f, a) => mentions_global(f, n) || a.iter().any(|x| mentions_global(x, n)),
        Ir::Let(_, x, b) => mentions_global(x, n) || mentions_global(b, n),
        Ir::Ctor(_, fs) => fs.iter().any(|x| mentions_global(x, n)),
        Ir::Case(s, arms) => {
            mentions_global(s, n) || arms.iter().any(|(_, b)| mentions_global(b, n))
        }
        _ => false,
    }
}

/// Free variables, in order of first occurrence.
fn free_vars(ir: &Ir, bound: &mut Vec<Var>, out: &mut Vec<Var>) {
    match ir {
        Ir::Var(v) => {
            if !bound.contains(v) && !out.contains(v) {
                out.push(*v);
            }
        }
        Ir::Lam(ps, b) => {
            let k = bound.len();
            bound.extend(ps);
            free_vars(b, bound, out);
            bound.truncate(k);
        }
        Ir::App(f, a) => {
            free_vars(f, bound, out);
            for x in a {
                free_vars(x, bound, out);
            }
        }
        Ir::Let(v, x, b) => {
            free_vars(x, bound, out);
            bound.push(*v);
            free_vars(b, bound, out);
            bound.pop();
        }
        Ir::Ctor(_, fs) => {
            for x in fs {
                free_vars(x, bound, out);
            }
        }
        Ir::Case(s, arms) => {
            free_vars(s, bound, out);
            for (fs, b) in arms {
                let k = bound.len();
                bound.extend(fs);
                free_vars(b, bound, out);
                bound.truncate(k);
            }
        }
        _ => {}
    }
}

/// The printed form of `ir` if it is a call of a global on atoms (a pure
/// computation: effects take a world token, a different one each time).
fn pure_key(ir: &Ir) -> Option<String> {
    let Ir::App(f, a) = ir else {
        return None;
    };
    if !matches!(**f, Ir::Global(_)) || a.is_empty() || !a.iter().all(is_atom) {
        return None;
    }
    let mut s = String::new();
    crate::export::write_ir(ir, &mut s, &mut Vec::new());
    Some(s)
}

fn wrap_lets(binds: Vec<(Var, Ir)>, body: Ir) -> Ir {
    binds
        .into_iter()
        .rev()
        .fold(body, |b, (v, e)| Ir::Let(v, Box::new(e), Box::new(b)))
}

/// How many times `v` occurs in `ir`.
fn var_count(ir: &Ir, v: Var) -> usize {
    match ir {
        Ir::Var(w) => usize::from(*w == v),
        Ir::Lam(_, b) => var_count(b, v),
        Ir::App(f, a) => var_count(f, v) + a.iter().map(|x| var_count(x, v)).sum::<usize>(),
        Ir::Let(_, x, b) => var_count(x, v) + var_count(b, v),
        Ir::Ctor(_, fs) => fs.iter().map(|x| var_count(x, v)).sum(),
        Ir::Case(s, arms) => {
            var_count(s, v) + arms.iter().map(|(_, b)| var_count(b, v)).sum::<usize>()
        }
        _ => 0,
    }
}

fn is_atom(ir: &Ir) -> bool {
    matches!(
        ir,
        Ir::Var(_) | Ir::Global(_) | Ir::Lit(_) | Ir::Erased | Ir::Str(_)
    )
}

impl Opt {
    pub fn new(defs: HashMap<Name, Ir>, prims: HashSet<Name>) -> Opt {
        let fresh = defs.values().map(max_var).max().unwrap_or(0) + 1;
        Opt {
            defs,
            prims,
            fresh,
            specs: HashMap::new(),
            added: Vec::new(),
            recursive: HashMap::new(),
            prim_arity: HashMap::new(),
            tag: String::new(),
        }
    }

    fn fresh(&mut self) -> Var {
        self.fresh += 1;
        self.fresh
    }

    fn is_recursive(&mut self, n: &Name) -> bool {
        if let Some(r) = self.recursive.get(n) {
            return *r;
        }
        let r = self.defs.get(n).is_some_and(|d| mentions_global(d, n));
        self.recursive.insert(n.clone(), r);
        r
    }

    /// A copy of `ir` with every binder renamed to a fresh variable and the
    /// free variables mapped by `sub`.
    fn rename(&mut self, ir: &Ir, sub: &mut HashMap<Var, Ir>) -> Ir {
        match ir {
            Ir::Var(v) => sub.get(v).cloned().unwrap_or(Ir::Var(*v)),
            Ir::Lam(ps, b) => {
                let nps: Vec<Var> = ps.iter().map(|_| self.fresh()).collect();
                for (p, q) in ps.iter().zip(&nps) {
                    sub.insert(*p, Ir::Var(*q));
                }
                let b = self.rename(b, sub);
                Ir::Lam(nps, Box::new(b))
            }
            Ir::App(f, a) => {
                let f = self.rename(f, sub);
                let a = a.iter().map(|x| self.rename(x, sub)).collect();
                Ir::App(Box::new(f), a)
            }
            Ir::Let(v, x, b) => {
                let x = self.rename(x, sub);
                let nv = self.fresh();
                sub.insert(*v, Ir::Var(nv));
                let b = self.rename(b, sub);
                Ir::Let(nv, Box::new(x), Box::new(b))
            }
            Ir::Ctor(t, fs) => Ir::Ctor(*t, fs.iter().map(|x| self.rename(x, sub)).collect()),
            Ir::Case(s, arms) => {
                let s = self.rename(s, sub);
                let arms = arms
                    .iter()
                    .map(|(fs, b)| {
                        let nfs: Vec<Var> = fs.iter().map(|_| self.fresh()).collect();
                        for (p, q) in fs.iter().zip(&nfs) {
                            sub.insert(*p, Ir::Var(*q));
                        }
                        (nfs, self.rename(b, sub))
                    })
                    .collect();
                Ir::Case(Box::new(s), arms)
            }
            other => other.clone(),
        }
    }

    /// Common subexpression elimination over a definition (see the
    /// module documentation). `seen` maps a pure call (its printed form,
    /// after `sub`) to the variable holding its value.
    /// Drops the parameters of definitions this run added (specializations)
    /// that every call passes `erased` (type arguments): each costs a push,
    /// a slot and a drop per call on the VM. Only a definition used fully
    /// applied everywhere qualifies (nothing outside the run names it), and
    /// it keeps at least one parameter (with none it would become a
    /// constant, evaluated once).
    pub fn drop_erased_params(&mut self) {
        let mut keep: HashMap<Name, Vec<bool>> = HashMap::new();
        for n in &self.added {
            if let Some(Ir::Lam(ps, _)) = self.defs.get(n) {
                keep.insert(n.clone(), vec![false; ps.len()]);
            }
        }
        fn scan(ir: &Ir, keep: &mut HashMap<Name, Vec<bool>>, bad: &mut HashSet<Name>) {
            match ir {
                Ir::App(f, args) => {
                    if let Ir::Global(g) = &**f {
                        if let Some(k) = keep.get_mut(g) {
                            if k.len() != args.len() {
                                bad.insert(g.clone());
                            } else {
                                for (i, a) in args.iter().enumerate() {
                                    if !matches!(a, Ir::Erased) {
                                        k[i] = true;
                                    }
                                }
                            }
                        }
                    } else {
                        scan(f, keep, bad);
                    }
                    for a in args {
                        scan(a, keep, bad);
                    }
                }
                Ir::Global(g) => {
                    bad.insert(g.clone());
                }
                Ir::Lam(_, b) => scan(b, keep, bad),
                Ir::Let(_, x, b) => {
                    scan(x, keep, bad);
                    scan(b, keep, bad);
                }
                Ir::Ctor(_, fs) => fs.iter().for_each(|x| scan(x, keep, bad)),
                Ir::Case(sc, arms) => {
                    scan(sc, keep, bad);
                    arms.iter().for_each(|(_, b)| scan(b, keep, bad));
                }
                _ => {}
            }
        }
        let mut bad = HashSet::new();
        for ir in self.defs.values() {
            scan(ir, &mut keep, &mut bad);
        }
        keep.retain(|n, k| !bad.contains(n) && k.contains(&false) && k.contains(&true));
        if keep.is_empty() {
            return;
        }
        fn subst_erased(ir: &Ir, vs: &[Var]) -> Ir {
            match ir {
                Ir::Var(v) if vs.contains(v) => Ir::Erased,
                Ir::Lam(ps, b) => Ir::Lam(ps.clone(), Box::new(subst_erased(b, vs))),
                Ir::App(f, a) => Ir::App(
                    Box::new(subst_erased(f, vs)),
                    a.iter().map(|x| subst_erased(x, vs)).collect(),
                ),
                Ir::Let(v, x, b) => Ir::Let(
                    *v,
                    Box::new(subst_erased(x, vs)),
                    Box::new(subst_erased(b, vs)),
                ),
                Ir::Ctor(t, fs) => Ir::Ctor(*t, fs.iter().map(|x| subst_erased(x, vs)).collect()),
                Ir::Case(sc, arms) => Ir::Case(
                    Box::new(subst_erased(sc, vs)),
                    arms.iter()
                        .map(|(fs, b)| (fs.clone(), subst_erased(b, vs)))
                        .collect(),
                ),
                other => other.clone(),
            }
        }
        fn rewrite(ir: &Ir, keep: &HashMap<Name, Vec<bool>>) -> Ir {
            match ir {
                Ir::App(f, args) => {
                    let args: Vec<Ir> = args.iter().map(|a| rewrite(a, keep)).collect();
                    if let Ir::Global(g) = &**f {
                        if let Some(k) = keep.get(g) {
                            let args = args
                                .into_iter()
                                .zip(k)
                                .filter(|(_, k)| **k)
                                .map(|(a, _)| a)
                                .collect();
                            return Ir::App(f.clone(), args);
                        }
                    }
                    Ir::App(Box::new(rewrite(f, keep)), args)
                }
                Ir::Lam(ps, b) => Ir::Lam(ps.clone(), Box::new(rewrite(b, keep))),
                Ir::Let(v, x, b) => {
                    Ir::Let(*v, Box::new(rewrite(x, keep)), Box::new(rewrite(b, keep)))
                }
                Ir::Ctor(t, fs) => Ir::Ctor(*t, fs.iter().map(|x| rewrite(x, keep)).collect()),
                Ir::Case(sc, arms) => Ir::Case(
                    Box::new(rewrite(sc, keep)),
                    arms.iter()
                        .map(|(fs, b)| (fs.clone(), rewrite(b, keep)))
                        .collect(),
                ),
                other => other.clone(),
            }
        }
        let names: Vec<Name> = self.defs.keys().cloned().collect();
        for n in names {
            let ir = rewrite(&self.defs[&n], &keep);
            let ir = match (keep.get(&n), ir) {
                (Some(k), Ir::Lam(ps, b)) => {
                    let gone: Vec<Var> = ps
                        .iter()
                        .zip(k)
                        .filter(|(_, k)| !**k)
                        .map(|(p, _)| *p)
                        .collect();
                    let ps = ps
                        .iter()
                        .zip(k)
                        .filter(|(_, k)| **k)
                        .map(|(p, _)| *p)
                        .collect();
                    Ir::Lam(ps, Box::new(subst_erased(&b, &gone)))
                }
                (_, ir) => ir,
            };
            self.defs.insert(n, ir);
        }
    }

    pub fn cse(&mut self, ir: &Ir) -> Ir {
        self.cse_in(ir, &mut HashMap::new(), &HashMap::new())
    }

    fn cse_in(&mut self, ir: &Ir, sub: &mut HashMap<Var, Var>, seen: &HashMap<String, Var>) -> Ir {
        match ir {
            Ir::Var(v) => Ir::Var(*sub.get(v).unwrap_or(v)),
            Ir::Lam(ps, b) => Ir::Lam(ps.clone(), Box::new(self.cse_in(b, sub, seen))),
            Ir::Let(v, x, b) => {
                let x = self.cse_in(x, sub, seen);
                if let Some(k) = pure_key(&x) {
                    if let Some(&y) = seen.get(&k) {
                        sub.insert(*v, y);
                        return self.cse_in(b, sub, seen);
                    }
                    let mut seen2 = seen.clone();
                    seen2.insert(k, *v);
                    let b = self.cse_in(b, sub, &seen2);
                    return Ir::Let(*v, Box::new(x), Box::new(b));
                }
                Ir::Let(*v, Box::new(x), Box::new(self.cse_in(b, sub, seen)))
            }
            Ir::App(f, a) => {
                let f = self.cse_in(f, sub, seen);
                let a: Vec<Ir> = a.iter().map(|x| self.cse_in(x, sub, seen)).collect();
                let (binds, a) = self.share_args(a, seen);
                wrap_lets(binds, Ir::App(Box::new(f), a))
            }
            Ir::Ctor(t, fs) => {
                let fs: Vec<Ir> = fs.iter().map(|x| self.cse_in(x, sub, seen)).collect();
                let (binds, fs) = self.share_args(fs, seen);
                wrap_lets(binds, Ir::Ctor(*t, fs))
            }
            Ir::Case(sc, arms) => {
                let sc = self.cse_in(sc, sub, seen);
                let arms = arms
                    .iter()
                    .map(|(fs, b)| (fs.clone(), self.cse_in(b, sub, seen)))
                    .collect();
                Ir::Case(Box::new(sc), arms)
            }
            other => other.clone(),
        }
    }

    /// Closed subterms of the definition `base` become constants named
    /// `base._cN` (added to `defs` and `added`).
    pub fn extract_closed(&mut self, base: &Name, ir: &Ir) -> Ir {
        let mut n = 0;
        match ir {
            // A constant is computed once already.
            Ir::Lam(..) => self.closed_in(base, ir, &mut n).0,
            _ => ir.clone(),
        }
    }

    fn closed_in(&mut self, base: &Name, ir: &Ir, n: &mut usize) -> (Ir, bool) {
        match ir {
            Ir::Lit(_) | Ir::Global(_) | Ir::Str(_) | Ir::Erased => (ir.clone(), true),
            Ir::Var(_) | Ir::Panic(_) => (ir.clone(), false),
            Ir::Lam(ps, b) => {
                let b = self.closed_child(base, b, n);
                (Ir::Lam(ps.clone(), Box::new(b)), false)
            }
            Ir::App(f, a) => {
                let (f2, fc) = self.closed_in(base, f, n);
                let parts: Vec<(Ir, bool)> = a.iter().map(|x| self.closed_in(base, x, n)).collect();
                if fc && matches!(f2, Ir::Global(_)) && parts.iter().all(|p| p.1) {
                    return (
                        Ir::App(Box::new(f2), parts.into_iter().map(|p| p.0).collect()),
                        true,
                    );
                }
                let f2 = if fc { self.lift(base, f2, n) } else { f2 };
                let a = parts
                    .into_iter()
                    .map(|(x, c)| if c { self.lift(base, x, n) } else { x })
                    .collect();
                (Ir::App(Box::new(f2), a), false)
            }
            Ir::Ctor(t, fs) => {
                let parts: Vec<(Ir, bool)> =
                    fs.iter().map(|x| self.closed_in(base, x, n)).collect();
                if parts.iter().all(|p| p.1) {
                    return (Ir::Ctor(*t, parts.into_iter().map(|p| p.0).collect()), true);
                }
                let fs = parts
                    .into_iter()
                    .map(|(x, c)| if c { self.lift(base, x, n) } else { x })
                    .collect();
                (Ir::Ctor(*t, fs), false)
            }
            Ir::Let(v, x, b) => {
                let x = self.closed_child(base, x, n);
                let b = self.closed_child(base, b, n);
                (Ir::Let(*v, Box::new(x), Box::new(b)), false)
            }
            Ir::Case(sc, arms) => {
                let sc = self.closed_child(base, sc, n);
                let arms = arms
                    .iter()
                    .map(|(fs, b)| (fs.clone(), self.closed_child(base, b, n)))
                    .collect();
                (Ir::Case(Box::new(sc), arms), false)
            }
        }
    }

    fn closed_child(&mut self, base: &Name, ir: &Ir, n: &mut usize) -> Ir {
        let (x, c) = self.closed_in(base, ir, n);
        if c {
            self.lift(base, x, n)
        } else {
            x
        }
    }

    /// A closed term worth a constant (a call, or a constructor with
    /// fields) becomes one; atoms stay.
    fn lift(&mut self, base: &Name, ir: Ir, n: &mut usize) -> Ir {
        let worth = match &ir {
            Ir::App(..) => true,
            Ir::Ctor(_, fs) => !fs.is_empty(),
            _ => false,
        };
        if !worth {
            return ir;
        }
        let name: Name = format!("{base}._c{}{n}", self.tag).as_str().into();
        *n += 1;
        self.defs.insert(name.clone(), ir);
        self.added.push(name.clone());
        Ir::Global(name)
    }

    /// Arguments: a pure call already in `seen` becomes its variable; one
    /// that occurs twice is bound once by a `let` around the node. Only up
    /// to the first argument that is neither an atom nor a pure call, so
    /// nothing moves ahead of an effect.
    fn share_args(
        &mut self,
        args: Vec<Ir>,
        seen: &HashMap<String, Var>,
    ) -> (Vec<(Var, Ir)>, Vec<Ir>) {
        let keys: Vec<Option<String>> = args.iter().map(pure_key).collect();
        let stop = args
            .iter()
            .zip(&keys)
            .position(|(a, k)| k.is_none() && !is_atom(a))
            .unwrap_or(args.len());
        let mut binds: Vec<(Var, Ir)> = Vec::new();
        let mut local: HashMap<String, Var> = HashMap::new();
        let mut out = Vec::with_capacity(args.len());
        for (i, (a, k)) in args.into_iter().zip(keys).enumerate() {
            let Some(k) = k.filter(|_| i < stop) else {
                out.push(a);
                continue;
            };
            if let Some(&y) = seen.get(&k).or_else(|| local.get(&k)) {
                out.push(Ir::Var(y));
                continue;
            }
            let v = self.fresh();
            local.insert(k, v);
            binds.push((v, a));
            out.push(Ir::Var(v));
        }
        // A call that occurs once stays in place.
        let mut uses: HashMap<Var, usize> = HashMap::new();
        for a in &out {
            if let Ir::Var(v) = a {
                *uses.entry(*v).or_default() += 1;
            }
        }
        let mut keep = Vec::new();
        for (v, e) in binds {
            if uses.get(&v).copied().unwrap_or(0) > 1 {
                keep.push((v, e));
            } else if let Some(slot) = out.iter_mut().find(|a| matches!(a, Ir::Var(w) if *w == v)) {
                *slot = e;
            }
        }
        (keep, out)
    }

    /// `(fun ps => body) args`, with as many arguments as parameters or
    /// more: atoms are substituted, other arguments bound by `let` in order.
    fn beta(&mut self, ps: &[Var], body: &Ir, args: Vec<Ir>, depth: u32) -> Ir {
        let mut sub = HashMap::new();
        let mut lets = Vec::new();
        let (now, rest) = args.split_at(ps.len());
        for (p, a) in ps.iter().zip(now) {
            if is_atom(a) || matches!(a, Ir::Lam(..)) && size(a) <= INLINE_SIZE {
                sub.insert(*p, a.clone());
            } else {
                let v = self.fresh();
                lets.push((v, a.clone()));
                sub.insert(*p, Ir::Var(v));
            }
        }
        let mut r = self.rename(body, &mut sub);
        if !rest.is_empty() {
            r = Ir::App(Box::new(r), rest.to_vec());
        }
        for (v, a) in lets.into_iter().rev() {
            r = Ir::Let(v, Box::new(a), Box::new(r));
        }
        self.simp(&r, depth + 1)
    }

    /// The constructor a scrutinee is known to be.
    fn known_ctor(&self, s: &Ir) -> Option<(u32, Vec<Ir>)> {
        match s {
            Ir::Ctor(t, fs) => Some((*t, fs.clone())),
            Ir::Global(g) => match self.defs.get(g) {
                Some(Ir::Ctor(t, fs)) if fs.iter().all(is_atom) => Some((*t, fs.clone())),
                _ => None,
            },
            _ => None,
        }
    }

    /// A global defined as a constructor whose fields are atoms or small
    /// functions (an instance such as `Monad IO`'s): fresh copies of them.
    fn known_record(&mut self, s: &Ir) -> Option<(u32, Vec<Ir>)> {
        let Ir::Global(g) = s else { return None };
        let Some(Ir::Ctor(t, fs)) = self.defs.get(g).cloned() else {
            return None;
        };
        if !fs
            .iter()
            .all(|f| is_atom(f) || matches!(f, Ir::Lam(..)) && size(f) <= INLINE_SIZE)
        {
            return None;
        }
        let fs = fs
            .iter()
            .map(|f| self.rename(f, &mut HashMap::new()))
            .collect();
        Some((t, fs))
    }

    /// Simplifies bottom-up: beta reduction, inlining, known `case`,
    /// specialization.
    pub fn simp(&mut self, ir: &Ir, depth: u32) -> Ir {
        if depth > 40 {
            return ir.clone();
        }
        match ir {
            Ir::Lam(ps, b) => Ir::Lam(ps.clone(), Box::new(self.simp(b, depth))),
            Ir::Let(v, x, b) => {
                let x = self.simp(x, depth);
                // `let v := (let w := a; e); b` = `let w := a; let v := e; b`
                if let Ir::Let(w, a, e) = &x {
                    let inner = Ir::Let(*v, e.clone(), b.clone());
                    return self.simp(&Ir::Let(*w, a.clone(), Box::new(inner)), depth + 1);
                }
                // `let v := e; case v of …` with `v` used nowhere else.
                if let Ir::Case(sv, arms) = &**b {
                    if matches!(&**sv, Ir::Var(w) if w == v)
                        && arms.iter().all(|(_, a)| var_count(a, *v) == 0)
                    {
                        return self.simp(&Ir::Case(Box::new(x), arms.clone()), depth + 1);
                    }
                }
                // An atom is substituted: `let x := inst; x a` (a method of a
                // one-method class, whose instance is the method itself).
                if is_atom(&x) || matches!(&x, Ir::Ctor(_, fs) if fs.is_empty()) {
                    let mut sub = HashMap::new();
                    sub.insert(*v, x);
                    let b = self.rename(b, &mut sub);
                    return self.simp(&b, depth + 1);
                }
                // A value (a function or a partial application) used once
                // moves to its use: building it has no effect.
                let value = match &x {
                    // Any size when it is called right away, not under a
                    // `fun`: beta reduction then removes it (the continuation
                    // of a `←` whose body is a large `if` chain).
                    Ir::Lam(..) => size(&x) <= 4 * INLINE_SIZE || head_use(b, *v),
                    Ir::App(g, a0) => self.is_partial(g, a0),
                    _ => false,
                };
                if value && var_count(b, *v) == 1 {
                    let mut sub = HashMap::new();
                    sub.insert(*v, x.clone());
                    let b = self.rename_free(b, &sub);
                    return self.simp(&b, depth + 1);
                }
                let b = self.simp(b, depth);
                // `let f := g a; let y := f b; e` with `f` used nowhere
                // else and `g a` partial: `let y := g a b; e`.
                if let (Ir::App(g, a0), Ir::Let(y, yx, e)) = (&x, &b) {
                    if let Ir::App(h, a1) = &**yx {
                        if matches!(&**h, Ir::Var(w) if w == v)
                            && self.is_partial(g, a0)
                            && a1.iter().all(|a| var_count(a, *v) == 0)
                            && var_count(e, *v) == 0
                        {
                            let mut all = a0.clone();
                            all.extend(a1.iter().cloned());
                            let call = Ir::App(g.clone(), all);
                            return Ir::Let(*y, Box::new(call), e.clone());
                        }
                    }
                }
                // `let f := g a; f b` with `f` used once and `g a` a partial
                // application (no effect to reorder): `g a b`.
                if let (Ir::App(g, a0), Ir::App(h, a1)) = (&x, &b) {
                    if matches!(&**h, Ir::Var(w) if w == v)
                        && self.is_partial(g, a0)
                        && a1.iter().all(|a| var_count(a, *v) == 0)
                    {
                        let mut all = a0.clone();
                        all.extend(a1.iter().cloned());
                        return self.app((**g).clone(), all, depth + 1);
                    }
                }
                if let Ir::Case(sv, arms) = &b {
                    if matches!(&**sv, Ir::Var(w) if w == v)
                        && arms.iter().all(|(_, a)| var_count(a, *v) == 0)
                    {
                        return Ir::Case(Box::new(x), arms.clone());
                    }
                }
                Ir::Let(*v, Box::new(x), Box::new(b))
            }
            // A global that is another global's alias (`instAddNat := Nat.add`).
            Ir::Global(g) => {
                let mut cur = g.clone();
                for _ in 0..16 {
                    match self.defs.get(&cur) {
                        Some(Ir::Global(h)) if h != &cur => cur = h.clone(),
                        _ => break,
                    }
                }
                Ir::Global(cur)
            }
            Ir::Ctor(t, fs) => Ir::Ctor(*t, fs.iter().map(|x| self.simp(x, depth)).collect()),
            Ir::Case(s, arms) => {
                let s = self.simp(s, depth);
                // `case (let v := x; e) of …` = `let v := x; case e of …`
                if let Ir::Let(v, x, e) = &s {
                    let c = Ir::Case(e.clone(), arms.clone());
                    return self.simp(&Ir::Let(*v, x.clone(), Box::new(c)), depth + 1);
                }
                // Case of case: when every inner arm ends in a known
                // constructor, the outer case moves into the inner arms and
                // each picks its arm. An outer arm used twice must be small.
                if let Ir::Case(s2, arms2) = &s {
                    let tags: Option<Vec<u32>> = arms2
                        .iter()
                        .map(|(_, b)| self.known_ctor(b).map(|k| k.0))
                        .collect();
                    if let Some(tags) = tags {
                        let mut seen = HashSet::new();
                        let dup = tags.iter().any(|t| !seen.insert(*t));
                        if !dup || arms.iter().all(|(_, b)| size(b) <= INLINE_SIZE) {
                            let arms2: Vec<(Vec<Var>, Ir)> = arms2
                                .iter()
                                .map(|(fs, b)| {
                                    let outer = Ir::Case(Box::new(b.clone()), arms.clone());
                                    let outer = self.rename(&outer, &mut HashMap::new());
                                    (fs.clone(), outer)
                                })
                                .collect();
                            return self.simp(&Ir::Case(s2.clone(), arms2), depth + 1);
                        }
                    }
                }
                if let Some((t, fs)) = self.known_ctor(&s).or_else(|| self.known_record(&s)) {
                    if let Some((vs, b)) = arms.get(t as usize) {
                        if vs.len() == fs.len() {
                            let body = Ir::Lam(vs.clone(), Box::new(b.clone()));
                            let Ir::Lam(vs, b) = body else { unreachable!() };
                            return self.beta(&vs, &b, fs, depth);
                        }
                    }
                }
                let arms: Vec<(Vec<Var>, Ir)> = arms
                    .iter()
                    .map(|(fs, b)| (fs.clone(), self.simp(b, depth)))
                    .collect();
                // `case b of | false => false | true => true` is `b`.
                if arms.iter().enumerate().all(|(i, (fs, b))| {
                    fs.is_empty() && matches!(b, Ir::Ctor(t, f) if *t as usize == i && f.is_empty())
                }) {
                    return s;
                }
                Ir::Case(Box::new(s), arms)
            }
            Ir::App(f, args) => {
                let f = self.simp(f, depth);
                let args: Vec<Ir> = args.iter().map(|x| self.simp(x, depth)).collect();
                self.app(f, args, depth)
            }
            other => other.clone(),
        }
    }

    fn app(&mut self, f: Ir, args: Vec<Ir>, depth: u32) -> Ir {
        match &f {
            Ir::Lam(ps, b) if args.len() >= ps.len() => {
                let (ps, b) = (ps.clone(), (**b).clone());
                return self.beta(&ps, &b, args, depth);
            }
            // `(let v := x; e) a` = `let v := x; e a` (the binders are unique).
            Ir::Let(v, x, e) if args.iter().all(|a| var_count(a, *v) == 0) => {
                let body = Ir::App(e.clone(), args);
                return self.simp(&Ir::Let(*v, x.clone(), Box::new(body)), depth + 1);
            }
            // `(case s of … ⇒ eᵢ) w` = `case s of … ⇒ eᵢ w` for atoms `w`.
            Ir::Case(sc, arms) if args.iter().all(is_atom) => {
                let arms: Vec<(Vec<Var>, Ir)> = arms
                    .iter()
                    .map(|(fs, b)| (fs.clone(), Ir::App(Box::new(b.clone()), args.clone())))
                    .collect();
                return self.simp(&Ir::Case(sc.clone(), arms), depth + 1);
            }
            Ir::App(g, a0) => {
                // `(f a) b` = `f a b`
                let mut all = a0.clone();
                all.extend(args);
                return self.app((**g).clone(), all, depth);
            }
            Ir::Global(g) if !self.prims.contains(g) => {
                if let Some(Ir::Lam(ps, b)) = self.defs.get(g).cloned() {
                    if args.len() >= ps.len() && !self.is_recursive(g) && size(&b) <= INLINE_SIZE {
                        return self.beta(&ps, &b, args, depth);
                    }
                    if args.len() == ps.len() && self.is_recursive(g) {
                        if let Some(r) = self.specialize(g, &ps, &b, &args, 0) {
                            return r;
                        }
                    }
                }
            }
            _ => {}
        }
        Ir::App(Box::new(f), args)
    }

    /// Whether `g a0` is a partial application of a global to values (no
    /// effect runs when it is built).
    fn is_partial(&self, g: &Ir, a0: &[Ir]) -> bool {
        let Ir::Global(n) = g else { return false };
        let partial = match self.defs.get(n) {
            Some(Ir::Lam(ps, _)) => a0.len() < ps.len(),
            Some(_) => false,
            None => self.prim_arity.get(n).is_some_and(|k| a0.len() < *k),
        };
        partial && a0.iter().all(|a| self.is_value(a))
    }

    /// An atom, a function, or a partial application of a global to values.
    fn is_value(&self, a: &Ir) -> bool {
        match a {
            Ir::Lam(..) => true,
            Ir::App(g, a0) => self.is_partial(g, a0),
            a => is_atom(a),
        }
    }

    /// How many arguments `g` takes, counting the world for the functions
    /// in `raised`.
    fn arity(&self, g: &Name, raised: &HashSet<Name>) -> Option<usize> {
        let n = match self.defs.get(g) {
            Some(Ir::Lam(ps, _)) => ps.len(),
            Some(_) => 0,
            None => *self.prim_arity.get(g)?,
        };
        Some(n + usize::from(raised.contains(g)))
    }

    /// Whether every result of `ir` (through `case` and `let`) is a function
    /// still waiting for an argument; and whether one of them is an `IO`
    /// action (`IO.bind`, `IO.pure`, or a function in `raised`).
    fn results_wait(&self, ir: &Ir, raised: &HashSet<Name>) -> Option<bool> {
        match ir {
            Ir::Case(_, arms) => {
                let mut io = false;
                for (_, b) in arms {
                    io |= self.results_wait(b, raised)?;
                }
                Some(io)
            }
            Ir::Let(_, _, b) => self.results_wait(b, raised),
            Ir::Lam(..) => Some(false),
            Ir::Panic(_) => Some(false),
            Ir::App(f, args) => {
                let Ir::Global(g) = &**f else { return None };
                let n = self.arity(g, raised)?;
                (args.len() < n)
                    .then(|| &**g == "IO.bind" || &**g == "IO.pure" || raised.contains(g))
            }
            Ir::Global(g) => {
                let n = self.arity(g, raised)?;
                (n > 0).then_some(raised.contains(g))
            }
            _ => None,
        }
    }

    /// `ir` applied to `w`, pushed into `case` arms and `let` bodies.
    fn apply_results(ir: &Ir, w: Var) -> Ir {
        match ir {
            Ir::Case(sc, arms) => Ir::Case(
                sc.clone(),
                arms.iter()
                    .map(|(fs, b)| (fs.clone(), Self::apply_results(b, w)))
                    .collect(),
            ),
            Ir::Let(v, x, b) => Ir::Let(*v, x.clone(), Box::new(Self::apply_results(b, w))),
            Ir::Panic(m) => Ir::Panic(m.clone()),
            Ir::App(f, args) => {
                let mut args = args.clone();
                args.push(Ir::Var(w));
                Ir::App(f.clone(), args)
            }
            other => Ir::App(Box::new(other.clone()), vec![Ir::Var(w)]),
        }
    }

    /// World passing (see the module comment): the largest set of
    /// functions whose results all wait for the world, given that the
    /// others in the set take it; each gets it as a parameter, and its body
    /// is simplified again (inlining `IO.bind` and `IO.pure`).
    pub fn raise_io(&mut self) -> Vec<Name> {
        let mut raised: HashSet<Name> = self
            .defs
            .iter()
            .filter(|(n, d)| {
                matches!(d, Ir::Lam(ps, _) if !ps.is_empty())
                    && &***n != "IO.bind"
                    && &***n != "IO.pure"
            })
            .map(|(n, _)| n.clone())
            .collect();
        loop {
            let drop: Vec<Name> = raised
                .iter()
                .filter(|n| {
                    let Some(Ir::Lam(_, b)) = self.defs.get(*n) else {
                        return true;
                    };
                    self.results_wait(b, &raised) != Some(true)
                })
                .cloned()
                .collect();
            if drop.is_empty() {
                break;
            }
            for n in drop {
                raised.remove(&n);
            }
        }
        let mut names: Vec<Name> = raised.into_iter().collect();
        names.sort();
        for n in &names {
            let Some(Ir::Lam(ps, b)) = self.defs.get(n).cloned() else {
                continue;
            };
            let w = self.fresh();
            let mut ps = ps.clone();
            ps.push(w);
            let body = Self::apply_results(&b, w);
            self.defs.insert(n.clone(), Ir::Lam(ps, Box::new(body)));
        }
        self.recursive.clear();
        for n in &names {
            if let Some(d) = self.defs.get(n).cloned() {
                // Twice: the first pass exposes known constructors.
                let d = self.simp(&d, 0);
                let d = self.simp(&d, 0);
                self.defs.insert(n.clone(), d);
            }
        }
        names
    }

    /// `g args` where some argument is a known function that `g` only
    /// calls or passes to itself at the same position.
    fn specialize(
        &mut self,
        g: &Name,
        ps: &[Var],
        body: &Ir,
        args: &[Ir],
        depth: u32,
    ) -> Option<Ir> {
        let i = (0..ps.len()).find(|&i| {
            let known = match &args[i] {
                Ir::Lam(..) => true,
                // A function, or an instance record (`Monad IO`): a loop
                // specialized to it sees the methods.
                Ir::Global(h) => {
                    self.defs
                        .get(h)
                        .is_some_and(|d| matches!(d, Ir::Lam(..) | Ir::Ctor(..)))
                        || self.prims.contains(h)
                }
                _ => false,
            };
            known && invariant(body, g, ps[i], i, ps.len())
        })?;
        let f = &args[i];
        let mut fvs = Vec::new();
        free_vars(f, &mut Vec::new(), &mut fvs);
        let key = format!("{g}#{i}#{f:?}");
        let spec = match self.specs.get(&key) {
            Some(s) => s.clone(),
            None => {
                if self.specs.len() >= MAX_SPECS {
                    return None;
                }
                let name: Name = format!("{g}._spec{}{}", self.tag, self.specs.len())
                    .as_str()
                    .into();
                self.specs.insert(key, name.clone());
                // Parameters: the others, then the function's free variables.
                let extra: Vec<Var> = fvs.iter().map(|_| self.fresh()).collect();
                let mut sub: HashMap<Var, Ir> = fvs
                    .iter()
                    .zip(&extra)
                    .map(|(v, e)| (*v, Ir::Var(*e)))
                    .collect();
                let f2 = self.rename(f, &mut sub);
                let mut new_ps: Vec<Var> = ps
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, p)| *p)
                    .collect();
                new_ps.extend(&extra);
                let extra_args: Vec<Ir> = extra.iter().map(|v| Ir::Var(*v)).collect();
                let body2 = redirect(body, g, i, ps.len(), &name, &extra_args);
                let mut sub2 = HashMap::new();
                sub2.insert(ps[i], f2);
                let body3 = self.rename_free(&body2, &sub2);
                // Placeholder so recursive specialization finds the name.
                self.defs.insert(name.clone(), Ir::Erased);
                let body4 = self.simp(&body3, 0);
                self.defs
                    .insert(name.clone(), Ir::Lam(new_ps, Box::new(body4)));
                self.recursive.insert(name.clone(), true);
                self.added.push(name.clone());
                name
            }
        };
        let mut new_args: Vec<Ir> = args
            .iter()
            .enumerate()
            .filter(|(j, _)| *j != i)
            .map(|(_, a)| a.clone())
            .collect();
        new_args.extend(fvs.iter().map(|v| Ir::Var(*v)));
        // Another known argument specializes the copy again.
        if depth < 8 {
            if let Some(Ir::Lam(ps2, b2)) = self.defs.get(&spec).cloned() {
                if ps2.len() == new_args.len() {
                    if let Some(r) = self.specialize(&spec, &ps2, &b2, &new_args, depth + 1) {
                        return Some(r);
                    }
                }
            }
        }
        Some(Ir::App(Box::new(Ir::Global(spec)), new_args))
    }

    /// Substitutes free variables without renaming binders (the body's
    /// binders are unique and distinct from the substituted terms' free
    /// variables, which are fresh).
    fn rename_free(&mut self, ir: &Ir, sub: &HashMap<Var, Ir>) -> Ir {
        match ir {
            Ir::Var(v) => sub.get(v).cloned().unwrap_or(Ir::Var(*v)),
            Ir::Lam(ps, b) => Ir::Lam(ps.clone(), Box::new(self.rename_free(b, sub))),
            Ir::App(f, a) => Ir::App(
                Box::new(self.rename_free(f, sub)),
                a.iter().map(|x| self.rename_free(x, sub)).collect(),
            ),
            Ir::Let(v, x, b) => Ir::Let(
                *v,
                Box::new(self.rename_free(x, sub)),
                Box::new(self.rename_free(b, sub)),
            ),
            Ir::Ctor(t, fs) => Ir::Ctor(*t, fs.iter().map(|x| self.rename_free(x, sub)).collect()),
            Ir::Case(s, arms) => Ir::Case(
                Box::new(self.rename_free(s, sub)),
                arms.iter()
                    .map(|(fs, b)| (fs.clone(), self.rename_free(b, sub)))
                    .collect(),
            ),
            other => other.clone(),
        }
    }
}

/// `p` (parameter `i` of `g`, which has `n` parameters) occurs in `body`
/// only as the head of an application or as argument `i` of a saturated
/// call of `g`; and `g` occurs only in such calls.
fn invariant(body: &Ir, g: &Name, p: Var, i: usize, n: usize) -> bool {
    match body {
        Ir::Var(v) => *v != p,
        Ir::Global(h) => h != g,
        Ir::App(f, a) => {
            if let Ir::Global(h) = &**f {
                if h == g {
                    return a.len() == n
                        && matches!(&a[i], Ir::Var(v) if *v == p)
                        && a.iter()
                            .enumerate()
                            .all(|(j, x)| j == i || invariant(x, g, p, i, n));
                }
            }
            let head_ok = match &**f {
                Ir::Var(v) if *v == p => true,
                f => invariant(f, g, p, i, n),
            };
            head_ok && a.iter().all(|x| invariant(x, g, p, i, n))
        }
        Ir::Lam(_, b) => invariant(b, g, p, i, n),
        Ir::Let(_, x, b) => invariant(x, g, p, i, n) && invariant(b, g, p, i, n),
        Ir::Ctor(_, fs) => fs.iter().all(|x| invariant(x, g, p, i, n)),
        Ir::Case(s, arms) => {
            (matches!(&**s, Ir::Var(v) if *v == p) || invariant(s, g, p, i, n))
                && arms.iter().all(|(_, b)| invariant(b, g, p, i, n))
        }
        _ => true,
    }
}

/// Recursive calls `g a` become `spec (a without a_i) extra`.
fn redirect(ir: &Ir, g: &Name, i: usize, n: usize, spec: &Name, extra: &[Ir]) -> Ir {
    let r = |x: &Ir| redirect(x, g, i, n, spec, extra);
    match ir {
        Ir::App(f, a) => {
            if let Ir::Global(h) = &**f {
                if h == g && a.len() == n {
                    let mut na: Vec<Ir> = a
                        .iter()
                        .enumerate()
                        .filter(|(j, _)| *j != i)
                        .map(|(_, x)| r(x))
                        .collect();
                    na.extend(extra.iter().cloned());
                    return Ir::App(Box::new(Ir::Global(spec.clone())), na);
                }
            }
            Ir::App(Box::new(r(f)), a.iter().map(r).collect())
        }
        Ir::Lam(ps, b) => Ir::Lam(ps.clone(), Box::new(r(b))),
        Ir::Let(v, x, b) => Ir::Let(*v, Box::new(r(x)), Box::new(r(b))),
        Ir::Ctor(t, fs) => Ir::Ctor(*t, fs.iter().map(r).collect()),
        Ir::Case(s, arms) => Ir::Case(
            Box::new(r(s)),
            arms.iter().map(|(fs, b)| (fs.clone(), r(b))).collect(),
        ),
        other => other.clone(),
    }
}

/// `v` occurs as the head of an application outside every `fun`.
fn head_use(ir: &Ir, v: Var) -> bool {
    match ir {
        Ir::App(f, a) => {
            matches!(&**f, Ir::Var(w) if *w == v)
                || head_use(f, v)
                || a.iter().any(|x| head_use(x, v))
        }
        Ir::Let(_, x, b) => head_use(x, v) || head_use(b, v),
        Ir::Case(s, arms) => head_use(s, v) || arms.iter().any(|(_, b)| head_use(b, v)),
        _ => false,
    }
}
