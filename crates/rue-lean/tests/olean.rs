//! Decoding the installed Lean toolchain's `Init.Prelude`; skipped when no
//! Lean toolchain is found.

use rue_lean::decl::{Expr, Kind, Level};
use rue_lean::{lean_libdir, open_module, Reader};

#[test]
fn prelude() {
    let Some(lib) = lean_libdir() else {
        eprintln!("no Lean toolchain: skipped");
        return;
    };
    let path = lib.join("Init/Prelude.olean");
    if !path.exists() {
        eprintln!("{} missing: skipped", path.display());
        return;
    }
    let olean = open_module(&path).expect("open");
    let mut r = Reader::new(&olean);
    let decls = r.decls().expect("decode every declaration");
    let find = |n: &str| decls.iter().find(|d| d.name.to_string() == n);

    // Theorems come with proofs (from the private part).
    let thms = decls
        .iter()
        .filter(|d| matches!(d.kind, Kind::Thm { .. }))
        .count();
    assert!(thms > 100, "only {thms} theorems");

    let nat = find("Nat").expect("Nat");
    match &nat.kind {
        Kind::Induct { ctors, nparams, .. } => {
            let cs: Vec<String> = ctors.iter().map(|c| c.to_string()).collect();
            assert_eq!(cs, ["Nat.zero", "Nat.succ"]);
            assert_eq!(*nparams, 0);
        }
        k => panic!("Nat is {k:?}"),
    }
    // `Nat : Type`, i.e. `Sort 1`.
    match &*nat.ty {
        Expr::Sort(l) => assert!(matches!(&**l, Level::Succ(z) if **z == Level::Zero)),
        e => panic!("Nat : {e:?}"),
    }

    // `Eq.rec` is a K-like recursor with one rule.
    match &find("Eq.rec").expect("Eq.rec").kind {
        Kind::Rec { k, rules, .. } => {
            assert!(*k);
            assert_eq!(rules.len(), 1);
        }
        k => panic!("Eq.rec is {k:?}"),
    }

    // The logical axioms are the expected ones.
    assert!(matches!(
        find("Classical.choice").expect("choice").kind,
        Kind::Axiom { .. }
    ));
    assert!(matches!(
        find("Quot.mk").expect("Quot.mk").kind,
        Kind::Quot(_)
    ));
}
