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

#[test]
fn import_into_rue_kernel() {
    use rue_lean::to_core::{Importer, Outcome};
    let Some(lib) = lean_libdir() else {
        eprintln!("no Lean toolchain: skipped");
        return;
    };
    if !lib.join("Init/Prelude.olean").exists() {
        eprintln!("no Init.Prelude: skipped");
        return;
    }
    let mut im = Importer::new(lib);
    im.load("Init.Prelude").expect("load");
    let base = im.env.groups().len();
    for n in ["Eq.symm", "congrArg", "Eq.trans", "eq_of_heq"] {
        assert_eq!(im.import(n), Outcome::Added, "{n}");
    }
    // Rue's prelude already has `Nat` and `Nat.rec`; Lean's agree.
    assert_eq!(im.import("Nat.rec"), Outcome::Matched);
    assert_eq!(im.outcome("Nat"), Some(&Outcome::Matched));
    assert_eq!(im.outcome("Eq.rec"), Some(&Outcome::Matched));
    // `Nat.mod_lt` unfolds Lean's `Nat.mod`, which is not Rue's: Lean's
    // `Nat.div` and `Nat.mod` are renamed, the others identified.
    assert_eq!(im.import("Nat.mod_lt"), Outcome::Added);
    assert_eq!(
        im.outcome("Nat.mod"),
        Some(&Outcome::Renamed("Lean.Builtin.Nat.mod".into()))
    );
    assert_eq!(im.import("Nat.add"), Outcome::Matched);
    // A compiler axiom is refused, and so is what rests on it.
    assert!(matches!(im.import("sorryAx"), Outcome::Refused(_)));
    assert!(matches!(im.import("lcProof"), Outcome::Refused(_)));

    // The printed `.core` rechecks in a fresh environment.
    let mut text = String::new();
    for g in &im.env.groups()[base..] {
        text.push_str(&rue_core::print::group_to_string(&im.env, g));
        text.push('\n');
    }
    let cmds = rue_core::syntax::parse_file(&text).expect("parse");
    let mut env = rue_core::prelude::environment();
    for c in &cmds {
        rue_core::add_command(&mut env, c)
            .unwrap_or_else(|e| panic!("`{}` refused on recheck: {e}", c.name()));
    }
    assert!(env.get("eq_of_heq").is_some());
}

#[test]
fn import_all_of_prelude() {
    use rue_lean::to_core::{Importer, Outcome};
    let Some(lib) = lean_libdir() else {
        eprintln!("no Lean toolchain: skipped");
        return;
    };
    if !lib.join("Init/Prelude.olean").exists() {
        eprintln!("no Init.Prelude: skipped");
        return;
    }
    let mut im = Importer::new(lib);
    im.load("Init.Prelude").expect("load");
    let base = im.env.groups().len();
    for n in im.names() {
        im.import(&n);
    }
    // The kernel refuses nothing: every refusal is an unsafe or partial
    // definition, an axiom Rue does not accept, or rests on one.
    for (n, o) in &im.outcomes {
        if let Outcome::Refused(why) = o {
            assert!(
                why.contains("unsafe")
                    || why.contains("partial")
                    || why.contains("axiom Rue does not accept")
                    || why.contains("which was refused"),
                "{n}: {why}"
            );
        }
    }
    assert_eq!(im.outcome("Nat.mod_lt"), Some(&Outcome::Added));
    let mut text = String::new();
    for g in &im.env.groups()[base..] {
        text.push_str(&rue_core::print::group_to_string(&im.env, g));
        text.push('\n');
    }
    let cmds = rue_core::syntax::parse_file(&text).expect("parse");
    let mut env = rue_core::prelude::environment();
    for c in &cmds {
        rue_core::add_command(&mut env, c)
            .unwrap_or_else(|e| panic!("`{}` refused on recheck: {e}", c.name()));
    }
}
