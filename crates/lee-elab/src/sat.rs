//! A small CDCL SAT solver that returns a certificate of unsatisfiability:
//! the clauses it learns (first UIP), each a RUP consequence of the formula
//! and the clauses before it, then the empty clause. The certificate is
//! checked in the kernel by `Sat.check` (`lib/Std/Sat.lee`), so nothing
//! here is trusted.
//!
//! Literals are nonzero integers: `v + 1` for variable `v`, `-(v + 1)`
//! for its negation.

pub enum Outcome {
    /// A model: the value of each variable.
    Sat(Vec<bool>),
    /// The learned clauses, ending with the empty clause.
    Unsat(Vec<Vec<i32>>),
    /// Gave up after too many conflicts.
    Unknown,
}

struct Solver {
    clauses: Vec<Vec<i32>>,
    /// 0 unassigned, 1 true, -1 false
    value: Vec<i8>,
    level: Vec<usize>,
    reason: Vec<Option<usize>>,
    trail: Vec<i32>,
    trail_lim: Vec<usize>,
}

fn var(l: i32) -> usize {
    (l.unsigned_abs() - 1) as usize
}

impl Solver {
    fn lit_value(&self, l: i32) -> i8 {
        let v = self.value[var(l)];
        if l > 0 {
            v
        } else {
            -v
        }
    }

    fn assign(&mut self, l: i32, reason: Option<usize>) {
        let v = var(l);
        self.value[v] = if l > 0 { 1 } else { -1 };
        self.level[v] = self.trail_lim.len();
        self.reason[v] = reason;
        self.trail.push(l);
    }

    /// Unit propagation to a fixed point: the index of a falsified clause.
    fn propagate(&mut self) -> Option<usize> {
        loop {
            let mut changed = false;
            for i in 0..self.clauses.len() {
                let mut unassigned = None;
                let mut count = 0;
                let mut sat = false;
                for &l in &self.clauses[i] {
                    match self.lit_value(l) {
                        1 => {
                            sat = true;
                            break;
                        }
                        0 => {
                            count += 1;
                            unassigned = Some(l);
                        }
                        _ => {}
                    }
                }
                if sat {
                    continue;
                }
                match (count, unassigned) {
                    (0, _) => return Some(i),
                    (1, Some(l)) => {
                        self.assign(l, Some(i));
                        changed = true;
                    }
                    _ => {}
                }
            }
            if !changed {
                return None;
            }
        }
    }

    /// The first-UIP clause for the conflict at clause `c`, and the level to
    /// jump back to.
    fn analyze(&self, c: usize) -> (Vec<i32>, usize) {
        let cur = self.trail_lim.len();
        let mut seen = vec![false; self.value.len()];
        let mut learned: Vec<i32> = Vec::new();
        let mut pending = 0;
        let mut clause = self.clauses[c].clone();
        let mut idx = self.trail.len();
        loop {
            for &l in &clause {
                let v = var(l);
                if seen[v] || self.level[v] == 0 {
                    continue;
                }
                seen[v] = true;
                if self.level[v] == cur {
                    pending += 1;
                } else {
                    learned.push(l);
                }
            }
            // the latest current-level literal on the trail that is seen
            let p = loop {
                idx -= 1;
                let p = self.trail[idx];
                if seen[var(p)] {
                    break p;
                }
            };
            pending -= 1;
            if pending == 0 {
                learned.insert(0, -p);
                break;
            }
            let r = self.reason[var(p)].expect("a propagated literal has a reason");
            clause = self.clauses[r]
                .iter()
                .copied()
                .filter(|&l| l != p)
                .collect();
        }
        let back = learned[1..]
            .iter()
            .map(|&l| self.level[var(l)])
            .max()
            .unwrap_or(0);
        (learned, back)
    }

    fn backjump(&mut self, lvl: usize) {
        let keep = self.trail_lim[lvl];
        for &l in &self.trail[keep..] {
            self.value[var(l)] = 0;
        }
        self.trail.truncate(keep);
        self.trail_lim.truncate(lvl);
    }
}

pub fn solve(nvars: usize, clauses: &[Vec<i32>], max_conflicts: usize) -> Outcome {
    let mut s = Solver {
        clauses: clauses.to_vec(),
        value: vec![0; nvars],
        level: vec![0; nvars],
        reason: vec![None; nvars],
        trail: Vec::new(),
        trail_lim: Vec::new(),
    };
    let mut learned: Vec<Vec<i32>> = Vec::new();
    let mut conflicts = 0;
    loop {
        if let Some(c) = s.propagate() {
            if s.trail_lim.is_empty() {
                learned.push(Vec::new());
                return Outcome::Unsat(learned);
            }
            conflicts += 1;
            if conflicts > max_conflicts {
                return Outcome::Unknown;
            }
            let (clause, back) = s.analyze(c);
            s.backjump(back);
            learned.push(clause.clone());
            s.clauses.push(clause.clone());
            if clause.len() == 1 {
                s.assign(clause[0], None);
            } else {
                let r = s.clauses.len() - 1;
                s.assign(clause[0], Some(r));
            }
            continue;
        }
        match (0..nvars).find(|&v| s.value[v] == 0) {
            None => return Outcome::Sat(s.value.iter().map(|&v| v > 0).collect()),
            Some(v) => {
                s.trail_lim.push(s.trail.len());
                s.assign(-(v as i32 + 1), None);
            }
        }
    }
}

/// The clauses (indices into `all`) unit propagation from the negation of
/// `c` uses to reach a conflict: those that became unit, then the falsified
/// one.
fn rup_hints(all: &[Vec<i32>], c: &[i32], nvars: usize) -> Option<Vec<usize>> {
    let mut val = vec![0i8; nvars];
    for &l in c {
        val[var(l)] = if l > 0 { -1 } else { 1 };
    }
    let lv = |val: &[i8], l: i32| if l > 0 { val[var(l)] } else { -val[var(l)] };
    let mut used = Vec::new();
    loop {
        let mut changed = false;
        for (i, cl) in all.iter().enumerate() {
            if cl.iter().any(|&l| lv(&val, l) == 1) {
                continue;
            }
            let mut open = cl.iter().copied().filter(|&l| lv(&val, l) == 0);
            match (open.next(), open.next()) {
                (None, _) => {
                    used.push(i);
                    return Some(used);
                }
                (Some(l), None) => {
                    val[var(l)] = if l > 0 { 1 } else { -1 };
                    used.push(i);
                    changed = true;
                }
                _ => {}
            }
        }
        if !changed {
            return None;
        }
    }
}

/// A certificate for `Sat.checkH`: the learned clauses that the final empty
/// clause needs, each with the positions of the clauses its propagation
/// uses in the checker's list (clauses added so far, newest first, then the
/// formula).
pub fn hinted(
    f: &[Vec<i32>],
    nvars: usize,
    learned: &[Vec<i32>],
) -> Option<Vec<(Vec<i32>, Vec<usize>)>> {
    let m = f.len();
    let mut all: Vec<Vec<i32>> = f.to_vec();
    let mut hints: Vec<Vec<usize>> = Vec::new();
    for c in learned {
        hints.push(rup_hints(&all, c, nvars)?);
        all.push(c.clone());
    }
    // Keep the learned clauses the last one depends on.
    let n = learned.len();
    let mut need = vec![false; n];
    if n > 0 {
        need[n - 1] = true;
    }
    for j in (0..n).rev() {
        if need[j] {
            for &g in &hints[j] {
                if g >= m {
                    need[g - m] = true;
                }
            }
        }
    }
    let kept: Vec<usize> = (0..n).filter(|&j| need[j]).collect();
    let mut rank = vec![usize::MAX; n];
    for (t, &j) in kept.iter().enumerate() {
        rank[j] = t;
    }
    let mut out = Vec::new();
    for (t, &j) in kept.iter().enumerate() {
        let pos: Vec<usize> = hints[j]
            .iter()
            .map(|&g| if g >= m { t - 1 - rank[g - m] } else { t + g })
            .collect();
        out.push((learned[j].clone(), pos));
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every learned clause must follow by unit propagation: a mini RUP
    /// checker mirroring `Sat.check`.
    fn rup(f: &[Vec<i32>], c: &[i32], nvars: usize) -> bool {
        let mut val = vec![0i8; nvars];
        for &l in c {
            val[var(l)] = if l > 0 { -1 } else { 1 };
        }
        let lv = |val: &[i8], l: i32| if l > 0 { val[var(l)] } else { -val[var(l)] };
        loop {
            let mut changed = false;
            for cl in f {
                if cl.iter().any(|&l| lv(&val, l) == 1) {
                    continue;
                }
                let open: Vec<i32> = cl.iter().copied().filter(|&l| lv(&val, l) == 0).collect();
                match open.len() {
                    0 => return true,
                    1 => {
                        val[var(open[0])] = if open[0] > 0 { 1 } else { -1 };
                        changed = true;
                    }
                    _ => {}
                }
            }
            if !changed {
                return false;
            }
        }
    }

    fn certified(f: &[Vec<i32>], nvars: usize) -> bool {
        let Outcome::Unsat(p) = solve(nvars, f, 100_000) else {
            return false;
        };
        let mut g = f.to_vec();
        for c in &p {
            if !rup(&g, c, nvars) {
                return false;
            }
            g.push(c.clone());
        }
        p.last().is_some_and(|c| c.is_empty())
    }

    fn php(pigeons: usize, holes: usize) -> (Vec<Vec<i32>>, usize) {
        let v = |p: usize, h: usize| (p * holes + h + 1) as i32;
        let mut f = Vec::new();
        for p in 0..pigeons {
            f.push((0..holes).map(|h| v(p, h)).collect());
        }
        for h in 0..holes {
            for p in 0..pigeons {
                for q in p + 1..pigeons {
                    f.push(vec![-v(p, h), -v(q, h)]);
                }
            }
        }
        (f, pigeons * holes)
    }

    #[test]
    fn pigeonhole_certificates_check() {
        for n in 2..6 {
            let (f, nv) = php(n + 1, n);
            assert!(certified(&f, nv), "php {}", n);
        }
    }

    #[test]
    fn hinted_certificates_check() {
        for n in 2..6 {
            let (f, nv) = php(n + 1, n);
            let Outcome::Unsat(p) = solve(nv, &f, 100_000) else {
                panic!("php {n}")
            };
            let h = hinted(&f, nv, &p).expect("hints");
            assert!(h.len() <= p.len());
            let mut list: Vec<Vec<i32>> = f.clone();
            for (c, hs) in &h {
                let sub: Vec<Vec<i32>> = hs.iter().map(|&i| list[i].clone()).collect();
                assert!(rup(&sub, c, nv), "php {n}");
                list.insert(0, c.clone());
            }
            assert!(h.last().is_some_and(|(c, _)| c.is_empty()));
        }
    }

    #[test]
    fn satisfiable_gives_a_model() {
        let f = vec![vec![1, 2], vec![-1], vec![-2, 3]];
        match solve(3, &f, 100) {
            Outcome::Sat(m) => assert!(!m[0] && m[1] && m[2]),
            _ => panic!("expected a model"),
        }
    }
}
