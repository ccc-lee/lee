//! Universe levels.
//!
//! `Sort 0` is `Prop`. `imax u v` is `0` when `v` is `0` and `max u v`
//! otherwise; it is the level of a Π type whose codomain lives in `Sort v`.
//!
//! [`Level::leq`] is a complete decision procedure for `u ≤ v` under every
//! assignment of naturals to the parameters: it splits on parameters that
//! occur under an `imax` until none remains, then compares max-plus normal forms.

use std::fmt;
use std::rc::Rc;

pub type Name = Rc<str>;

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Level {
    Zero,
    Succ(Rc<Level>),
    Max(Rc<Level>, Rc<Level>),
    IMax(Rc<Level>, Rc<Level>),
    Param(Name),
    /// A level metavariable: only the elaborator makes these.
    MVar(u64),
}

impl Level {
    pub fn succ(l: Level) -> Level {
        Level::Succ(Rc::new(l))
    }
    pub fn max(a: Level, b: Level) -> Level {
        Level::Max(Rc::new(a), Rc::new(b))
    }
    pub fn imax(a: Level, b: Level) -> Level {
        Level::IMax(Rc::new(a), Rc::new(b))
    }
    pub fn param(n: &str) -> Level {
        Level::Param(n.into())
    }
    pub fn of_nat(n: u32) -> Level {
        let mut l = Level::Zero;
        for _ in 0..n {
            l = Level::succ(l);
        }
        l
    }

    pub fn has_mvar(&self) -> bool {
        match self {
            Level::Zero | Level::Param(_) => false,
            Level::MVar(_) => true,
            Level::Succ(a) => a.has_mvar(),
            Level::Max(a, b) | Level::IMax(a, b) => a.has_mvar() || b.has_mvar(),
        }
    }

    /// Parameters that occur in the level.
    pub fn params(&self, out: &mut Vec<Name>) {
        match self {
            Level::Zero | Level::MVar(_) => {}
            Level::Succ(a) => a.params(out),
            Level::Max(a, b) | Level::IMax(a, b) => {
                a.params(out);
                b.params(out);
            }
            Level::Param(p) => {
                if !out.contains(p) {
                    out.push(p.clone())
                }
            }
        }
    }

    pub fn instantiate(&self, ps: &[Name], ls: &[Level]) -> Level {
        match self {
            Level::Zero | Level::MVar(_) => self.clone(),
            Level::Succ(a) => Level::succ(a.instantiate(ps, ls)),
            Level::Max(a, b) => Level::max(a.instantiate(ps, ls), b.instantiate(ps, ls)),
            Level::IMax(a, b) => Level::imax(a.instantiate(ps, ls), b.instantiate(ps, ls)),
            Level::Param(p) => match ps.iter().position(|q| q == p) {
                Some(i) => ls[i].clone(),
                None => self.clone(),
            },
        }
    }

    /// Is the level `0` under every assignment?
    pub fn is_zero(&self) -> bool {
        Level::Zero.leq(self) && self.leq(&Level::Zero)
    }

    /// Is the level at least `1` under every assignment?
    pub fn is_nonzero(&self) -> bool {
        Level::of_nat(1).leq(self)
    }

    /// `self ≤ other` under every assignment of the parameters.
    pub fn leq(&self, other: &Level) -> bool {
        leq_split(self, other, 0)
    }

    pub fn equiv(&self, other: &Level) -> bool {
        self == other || (self.leq(other) && other.leq(self))
    }
}

/// Finds a parameter in the second argument of an `imax` that cannot be
/// simplified away.
fn imax_param(l: &Level) -> Option<Name> {
    match l {
        Level::Zero | Level::Param(_) | Level::MVar(_) => None,
        Level::Succ(a) => imax_param(a),
        Level::Max(a, b) => imax_param(a).or_else(|| imax_param(b)),
        Level::IMax(a, b) => {
            let mut ps = Vec::new();
            b.params(&mut ps);
            ps.into_iter().next().or_else(|| imax_param(a))
        }
    }
}

/// Splitting on a parameter p: p = 0, or p = q + 1 for some q ≥ 0 (we reuse
/// the name p for q, as it is universally quantified).
fn leq_split(a: &Level, b: &Level, depth: u32) -> bool {
    let (a, b) = (&simp_imax(a), &simp_imax(b));
    let p = imax_param(a).or_else(|| imax_param(b));
    match p {
        // After simplification an `imax` whose second argument has no
        // parameter cannot remain; refuse (soundly) if one does.
        None if has_imax(a) || has_imax(b) => false,
        None => leq_maxplus(&normalize(a), &normalize(b)),
        Some(p) => {
            // Each split removes p from imax position in a way that strictly
            // shrinks the imax structure, so depth is bounded by the number of
            // params, but guard anyway: a refusal is sound, an answer of `true`
            // must never be.
            if depth > 64 {
                return false;
            }
            let ps = [p.clone()];
            let zero = [Level::Zero];
            let succ = [Level::succ(Level::Param(p.clone()))];
            let (a0, b0) = (
                simp_imax(&a.instantiate(&ps, &zero)),
                simp_imax(&b.instantiate(&ps, &zero)),
            );
            let (a1, b1) = (
                simp_imax(&a.instantiate(&ps, &succ)),
                simp_imax(&b.instantiate(&ps, &succ)),
            );
            leq_split(&a0, &b0, depth + 1) && leq_split(&a1, &b1, depth + 1)
        }
    }
}

/// Removes `imax` nodes whose second argument is known to be zero or nonzero
/// without parameters in doubt, and distributes `imax` over `max`.
fn simp_imax(l: &Level) -> Level {
    match l {
        Level::Zero | Level::Param(_) | Level::MVar(_) => l.clone(),
        Level::Succ(a) => Level::succ(simp_imax(a)),
        Level::Max(a, b) => Level::max(simp_imax(a), simp_imax(b)),
        Level::IMax(a, b) => {
            let (a, b) = (simp_imax(a), simp_imax(b));
            match &b {
                Level::Zero => Level::Zero,
                Level::Succ(_) => Level::max(a, b),
                // imax a (max b c) = max (imax a b) (imax a c)
                Level::Max(x, y) => Level::max(
                    simp_imax(&Level::imax(a.clone(), (**x).clone())),
                    simp_imax(&Level::imax(a, (**y).clone())),
                ),
                // imax a (imax b c) = max (imax a c) (imax b c)
                Level::IMax(x, y) => Level::max(
                    simp_imax(&Level::imax(a, (**y).clone())),
                    simp_imax(&Level::imax((**x).clone(), (**y).clone())),
                ),
                Level::Param(_) | Level::MVar(_) => Level::imax(a, b),
            }
        }
    }
}

fn has_imax(l: &Level) -> bool {
    match l {
        Level::Zero | Level::Param(_) | Level::MVar(_) => false,
        Level::Succ(a) => has_imax(a),
        Level::Max(a, b) => has_imax(a) || has_imax(b),
        Level::IMax(..) => true,
    }
}

/// A max-plus normal form: the max of `base + offset` terms, where a base of
/// `None` is the constant 0.
type MaxPlus = Vec<(Option<Name>, u64)>;

/// Only called on levels without `imax`.
fn normalize(l: &Level) -> MaxPlus {
    fn go(l: &Level, k: u64, out: &mut MaxPlus) {
        match l {
            Level::Zero => out.push((None, k)),
            Level::Param(p) => out.push((Some(p.clone()), k)),
            Level::MVar(m) => out.push((Some(format!("?{m}").into()), k)),
            Level::Succ(a) => go(a, k + 1, out),
            Level::Max(a, b) => {
                go(a, k, out);
                go(b, k, out);
            }
            Level::IMax(..) => unreachable!("normalize is called on imax-free levels"),
        }
    }
    let mut out = Vec::new();
    go(l, 0, &mut out);
    out
}

fn leq_maxplus(a: &MaxPlus, b: &MaxPlus) -> bool {
    // a ≤ b iff each term of a is dominated by some term of b.
    a.iter().all(|(base, k)| match base {
        // constant k ≤ (x + k') if k' ≥ k, for any base x
        None => b.iter().any(|(_, k2)| k2 >= k),
        Some(p) => b.iter().any(|(b2, k2)| b2.as_ref() == Some(p) && k2 >= k),
    })
}

/// A level as an argument of `max`: parenthesized when compound.
fn atom(l: &Level) -> String {
    let s = l.to_string();
    if s.contains('+') && !s.starts_with('(') || s.contains('+') && !s.ends_with(')') {
        format!("({s})")
    } else {
        s
    }
}

impl fmt::Display for Level {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        // Collapse succ chains: u+2, 3.
        let mut k = 0u32;
        let mut cur = self;
        while let Level::Succ(a) = cur {
            k += 1;
            cur = a;
        }
        match (cur, k) {
            (Level::Zero, k) => write!(f, "{k}"),
            (Level::Param(p), 0) => write!(f, "{p}"),
            (Level::Param(p), k) => write!(f, "{p}+{k}"),
            (Level::MVar(m), 0) => write!(f, "?u{m}"),
            (Level::MVar(m), k) => write!(f, "?u{m}+{k}"),
            (Level::Max(a, b), 0) => write!(f, "(max {} {})", atom(a), atom(b)),
            (Level::IMax(a, b), 0) => write!(f, "(imax {} {})", atom(a), atom(b)),
            (inner, k) => write!(f, "({inner})+{k}"),
        }
    }
}

impl fmt::Debug for Level {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{self}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn u() -> Level {
        Level::param("u")
    }
    fn v() -> Level {
        Level::param("v")
    }

    #[test]
    fn basics() {
        assert!(Level::Zero.leq(&u()));
        assert!(u().leq(&Level::succ(u())));
        assert!(!Level::succ(u()).leq(&u()));
        assert!(!u().leq(&v()));
        assert!(u().leq(&Level::max(v(), u())));
        assert!(Level::max(u(), v()).equiv(&Level::max(v(), u())));
        assert!(!Level::of_nat(1).leq(&u()));
        assert!(Level::of_nat(1).leq(&Level::succ(u())));
    }

    #[test]
    fn imax() {
        // imax u 0 = 0
        assert!(Level::imax(u(), Level::Zero).is_zero());
        // imax u (v+1) = max u (v+1)
        assert!(Level::imax(u(), Level::succ(v())).equiv(&Level::max(u(), Level::succ(v()))));
        // imax u v ≤ max u v, but not ≥
        assert!(Level::imax(u(), v()).leq(&Level::max(u(), v())));
        assert!(!Level::max(u(), v()).leq(&Level::imax(u(), v())));
        // imax u u = u
        assert!(Level::imax(u(), u()).equiv(&u()));
        // imax 1 v is not nonzero (v may be 0)
        assert!(!Level::imax(Level::of_nat(1), v()).is_nonzero());
        // v ≤ imax u v
        assert!(v().leq(&Level::imax(u(), v())));
        assert!(!u().leq(&Level::imax(u(), v())));
    }
}
