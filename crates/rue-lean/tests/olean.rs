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

/// All of `Init.Data.List.Lemmas` (with the `Nat` and `Bool` lemmas it
/// rests on, about 13 000 declarations): the kernel refuses only the two
/// equation lemmas about Lean's compiled forms of Rue's builtins, and the
/// output rechecks.
#[test]
fn import_list_lemmas() {
    // Deep terms: a larger stack than a test thread's, as the CLI has.
    std::thread::Builder::new()
        .stack_size(1 << 28)
        .spawn(list_lemmas)
        .expect("spawn")
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e));
}

fn list_lemmas() {
    use rue_lean::to_core::{Importer, Outcome};
    let Some(lib) = lean_libdir() else {
        eprintln!("no Lean toolchain: skipped");
        return;
    };
    if !lib.join("Init/Data/List/Lemmas.olean").exists() {
        eprintln!("no Init.Data.List.Lemmas: skipped");
        return;
    }
    let mut im = Importer::new(lib);
    im.load("Init.Data.List.Lemmas").expect("load");
    let base = im.env.groups().len();
    for n in im.names() {
        im.import(&n);
    }
    // `Nat.beq.eq_def` unfolds Lean's structural-recursion form of
    // `Nat.beq`, a kernel builtin in Rue; `Nat.rec_eq_recCompiled` states
    // that `Nat.rec` equals Lean's compiled form (multiplicity 0 motive).
    let known = ["Nat.beq.eq_def", "Nat.rec_eq_recCompiled"];
    for (n, o) in &im.outcomes {
        if let Outcome::Refused(why) = o {
            assert!(
                known.contains(&n.as_str())
                    || why.contains("unsafe")
                    || why.contains("partial")
                    || why.contains("axiom Rue does not accept")
                    || why.contains("which was refused"),
                "{n}: {why}"
            );
        }
    }
    for n in [
        "List.length_append",
        "List.reverse_reverse",
        "Nat.add_comm",
        "Unit.ext",
    ] {
        assert!(
            matches!(im.outcome(n), Some(Outcome::Added | Outcome::Matched)),
            "{n}: {:?}",
            im.outcome(n)
        );
    }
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

/// `Array`, `Fin` and `Option`: every refusal is an expected one (unsafe,
/// partial, compiler axioms, the two kernel-builtin differences), and a
/// few theorems are in.
#[test]
fn import_array_fin_option() {
    std::thread::Builder::new()
        .stack_size(1 << 28)
        .spawn(array_fin_option)
        .expect("spawn")
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e));
}

fn array_fin_option() {
    use rue_lean::to_core::{Importer, Outcome};
    let Some(lib) = lean_libdir() else {
        eprintln!("no Lean toolchain: skipped");
        return;
    };
    let mods = [
        "Init.Data.Array.Basic",
        "Init.Data.Fin.Basic",
        "Init.Data.Option.Lemmas",
    ];
    if mods
        .iter()
        .any(|m| !lib.join(format!("{}.olean", m.replace('.', "/"))).exists())
    {
        eprintln!("modules missing: skipped");
        return;
    }
    let mut im = Importer::new(lib);
    for m in mods {
        im.load(m).expect("load");
    }
    for n in im.names() {
        im.import(&n);
    }
    let known = ["Nat.beq.eq_def", "Nat.rec_eq_recCompiled"];
    for (n, o) in &im.outcomes {
        if let Outcome::Refused(why) = o {
            assert!(
                known.contains(&n.as_str())
                    || why.contains("unsafe")
                    || why.contains("partial")
                    || why.contains("axiom Rue does not accept")
                    || why.contains("which was refused"),
                "{n}: {why}"
            );
        }
    }
    for n in ["Option.mem_some", "Fin.ne_of_val_ne", "Array.size_push"] {
        assert!(
            matches!(im.outcome(n), Some(Outcome::Added | Outcome::Matched)),
            "{n}: {:?}",
            im.outcome(n)
        );
    }
}
