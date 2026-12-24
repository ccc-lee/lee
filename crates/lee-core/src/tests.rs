use crate::env::Environment;
use crate::expr::{Expr, Kind};
use crate::print::group_to_string;
use crate::syntax::parse_file;
use crate::tc::TypeChecker;
use crate::{add_command, prelude};

fn load(src: &str) -> Result<Environment, String> {
    let mut env = prelude::environment();
    for c in parse_file(src).map_err(|e| e.to_string())? {
        add_command(&mut env, &c).map_err(|e| format!("{}: {e}", c.name()))?;
    }
    Ok(env)
}

fn refuses(src: &str, want: &str) {
    match load(src) {
        Ok(_) => panic!("accepted, expected refusal containing `{want}`:\n{src}"),
        Err(e) => assert!(e.contains(want), "refused with `{e}`, expected `{want}`"),
    }
}

const BASICS: &str = include_str!("../../../tests/core/accept/basics.core");

#[test]
fn prelude_loads() {
    let env = prelude::environment();
    assert!(env.get("Nat.rec").is_some());
    assert!(env.get("Bool.rec").is_some());
}

/// Normalizes a closed `Nat` term to a number by repeated whnf.
fn to_num(tc: &mut TypeChecker, e: &Expr) -> u64 {
    let w = tc.whnf(e).unwrap();
    match w.kind() {
        Kind::Nat(n) => n.to_u64().unwrap(),
        Kind::Const(n, _) if &**n == "Nat.zero" => 0,
        Kind::App(f, a) if f.const_name().is_some_and(|n| &**n == "Nat.succ") => 1 + to_num(tc, a),
        _ => panic!("not a numeral: {w:?}"),
    }
}

fn to_bool(tc: &mut TypeChecker, e: &Expr) -> bool {
    let w = tc.whnf(e).unwrap();
    match w.const_name().map(|n| &**n) {
        Some("Bool.true") => true,
        Some("Bool.false") => false,
        _ => panic!("not a boolean: {w:?}"),
    }
}

/// The kernel's native `Nat` operations agree with the prelude's definitions.
#[test]
fn native_nat_agrees_with_definitions() {
    let env = prelude::environment();
    let num = |n: u64| {
        // Constructor form, so that the unaccelerated path cannot use literals.
        let mut e = Expr::cnst("Nat.zero".into(), vec![]);
        for _ in 0..n {
            e = Expr::app(Expr::cnst("Nat.succ".into(), vec![]), e);
        }
        e
    };
    for op in crate::tc::names::NAT_BINOPS {
        for a in 0..9u64 {
            for b in 0..9u64 {
                if op == "Nat.pow" && a.pow(b as u32) > 200 {
                    continue;
                }
                let e = Expr::apps(Expr::cnst(op.into(), vec![]), [num(a), num(b)]);
                let el = Expr::apps(
                    Expr::cnst(op.into(), vec![]),
                    [Expr::nat_u64(a), Expr::nat_u64(b)],
                );
                let mut slow = TypeChecker::new(&env, vec![], vec![]);
                slow.native_nat = false;
                let mut fast = TypeChecker::new(&env, vec![], vec![]);
                if op == "Nat.beq" || op == "Nat.ble" {
                    assert_eq!(
                        to_bool(&mut slow, &e),
                        to_bool(&mut fast, &el),
                        "{op} {a} {b}"
                    );
                } else {
                    assert_eq!(
                        to_num(&mut slow, &e),
                        to_num(&mut fast, &el),
                        "{op} {a} {b}"
                    );
                }
            }
        }
    }
}

#[test]
fn native_nat_on_big_literals() {
    let env = load("").unwrap();
    let mut tc = TypeChecker::new(&env, vec![], vec![]);
    let big = crate::bignum::BigNat::parse("123456789012345678901234567890").unwrap();
    let e = Expr::apps(
        Expr::cnst("Nat.mul".into(), vec![]),
        [Expr::nat(big.clone()), Expr::nat(big.clone())],
    );
    let w = tc.whnf(&e).unwrap();
    assert_eq!(format!("{w:?}"), big.mul(&big).to_string());
}

/// Printing, parsing and printing again gives the same text.
#[test]
fn print_parse_roundtrip() {
    let env = load(BASICS).unwrap();
    for g in env.groups() {
        let text = group_to_string(&env, g);
        if text.starts_with("--") {
            continue;
        }
        let cmds = parse_file(&text).unwrap_or_else(|e| panic!("reparse {}: {e}\n{text}", g[0]));
        assert_eq!(cmds.len(), 1, "{text}");
    }
    // The whole environment, reprinted and rechecked from scratch, reprints the same.
    let printed: String = env
        .groups()
        .iter()
        .skip(prelude_groups())
        .map(|g| group_to_string(&env, g))
        .collect();
    let env2 = load(&printed).unwrap_or_else(|e| panic!("{e}\n{printed}"));
    let printed2: String = env2
        .groups()
        .iter()
        .skip(prelude_groups())
        .map(|g| group_to_string(&env2, g))
        .collect();
    assert_eq!(printed, printed2);
}

fn prelude_groups() -> usize {
    prelude::environment().groups().len()
}

#[test]
fn basics_accepted() {
    load(BASICS).unwrap();
}

#[test]
fn axioms_listed() {
    let env = load("axiom Foo : Prop\naxiom foo : Foo\ntheorem t : Foo := foo").unwrap();
    assert_eq!(
        env.axioms_of("t"),
        vec!["Foo".into(), "foo".into()] as Vec<crate::Name>
    );
    let env = load(BASICS).unwrap();
    assert!(env.axioms_of("Nat.add_assoc").is_empty());
}

#[test]
fn refusals() {
    refuses("def x : Nat := y", "unknown constant `y`");
    refuses("def Nat.add : Nat := 0", "already declared");
    refuses("theorem t : Nat := 0", "not a proposition");
    refuses("def x : Bool := 0", "declared type");
    refuses(
        "def x.{u} : Sort v := Prop",
        "unknown universe parameter `v`",
    );
    refuses("inductive Big : Type\n  | mk : Type → Big", "too large");
    refuses(
        "inductive Neg : Type\n  | mk : (Neg → Bool) → Neg",
        "not strictly positive",
    );
    refuses("inductive W : Type\n  | mk : W → Nat", "must return `W`");
    // Elimination of a proof of a disjunction into Type is refused.
    refuses(
        "inductive Or2 (a b : Prop) : Prop\n  | inl : a → Or2 a b\n  | inr : b → Or2 a b\n\
         def f : (a b : Prop) → Or2 a b → Bool := fun (a b : Prop) (h : Or2 a b) => \
         Or2.rec.{1} a b (fun (h2 : Or2 a b) => Bool) (fun (x : a) => Bool.true) (fun (x : b) => Bool.false) h",
        "universe arguments",
    );
    // An opaque definition does not unfold unless asked.
    let eq = "inductive Eq.{u} {α : Sort u} (a : α) : α → Prop\n  | refl : Eq.{u} α a a\n";
    refuses(
        &format!("{eq}def two : Nat := 2\ntheorem t : Eq.{{1}} Nat two 2 := Eq.refl.{{1}} Nat 2"),
        "declared type",
    );
    load(&format!("{eq}def two : Nat := 2\ntheorem t : Eq.{{1}} Nat two 2\n  unfolding two := Eq.refl.{{1}} Nat 2"))
        .unwrap();
    // Arithmetic on literals is by computation.
    load(&format!(
        "{eq}theorem t : Eq.{{1}} Nat (Nat.mul 6 7) 42 := Eq.refl.{{1}} Nat 42"
    ))
    .unwrap();
    refuses(
        &format!("{eq}theorem t : Eq.{{1}} Nat (Nat.mul 6 7) 43 := Eq.refl.{{1}} Nat 42"),
        "declared type",
    );
    // A literal is its constructor form.
    load(&format!("{eq}theorem t : Eq.{{1}} Nat 3 (Nat.succ (Nat.succ (Nat.succ Nat.zero))) := Eq.refl.{{1}} Nat 3"))
        .unwrap();
}

/// Proof irrelevance: any two proofs of a proposition are equal.
#[test]
fn proof_irrelevance() {
    let src = "inductive Eq.{u} {α : Sort u} (a : α) : α → Prop\n  | refl : Eq.{u} α a a\n\
        axiom P : Prop\naxiom p : P\naxiom q : P\n\
        theorem t : Eq.{0} P p q := Eq.refl.{0} P p";
    load(src).unwrap();
}

#[test]
fn level_printing_roundtrips() {
    let src = "inductive P.{u, v} (α : Sort (u+1)) (β : Sort (v+1)) : Sort (max (u+1) (v+1))\n  | mk : α → β → P.{u, v} α β\n";
    let mut env = crate::prelude::environment();
    for c in crate::syntax::parse_file(src).unwrap() {
        crate::add_command(&mut env, &c).unwrap();
    }
    let text = crate::print::group_to_string(&env, &env.groups().last().unwrap().clone());
    assert!(text.contains("(max (u+1) (v+1))"), "{text}");
    crate::syntax::parse_file(&text).unwrap();
}

/// A constructor whose short name is a `.core` keyword (`RiscV.AmoOp.max`)
/// prints as `_root_.T.max`, which parses back.
#[test]
fn keyword_constructor_roundtrip() {
    let src =
        "inductive Op : Type\n  | _root_.Op.max : Op\n  | _root_.Op.imax : Op\n  | add : Op\n";
    let env = load(src).unwrap();
    assert!(env.get("Op.max").is_some());
    let g = env.groups().last().unwrap().clone();
    let text = group_to_string(&env, &g);
    assert!(text.contains("_root_.Op.max"), "{text}");
    let env2 = load(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    assert_eq!(group_to_string(&env2, env2.groups().last().unwrap()), text);
}
