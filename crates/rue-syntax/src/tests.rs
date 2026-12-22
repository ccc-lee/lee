use crate::ast::*;
use crate::parse_file;

fn parse(src: &str) -> Vec<Decl> {
    parse_file(src).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn count_arms(e: &Expr) -> usize {
    match &e.kind {
        ExprKind::Match(_, _, arms) => arms.len(),
        _ => panic!("not a match: {e:?}"),
    }
}

#[test]
fn declarations() {
    let ds = parse(
        "inductive List (α : Type) where
  | nil : List α
  | cons (head : α) (tail : List α) : List α

structure Point where
  x : Nat
  y : Nat := 0

def add (a b : Nat) : Nat := a + b * 2

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem t : ∀ (n : Nat), n = n := fun n => rfl

instance : Add Point where
  add p q := ⟨p.x + q.x, p.y + q.y⟩
",
    );
    assert_eq!(ds.len(), 6);
    match &ds[0] {
        Decl::Inductive { ctors, .. } => assert_eq!(ctors.len(), 2),
        d => panic!("{d:?}"),
    }
    match &ds[1] {
        Decl::Structure { fields, .. } => assert_eq!(fields.len(), 2),
        d => panic!("{d:?}"),
    }
    match &ds[3] {
        Decl::Def {
            body: DefBody::Arms(arms),
            ..
        } => assert_eq!(arms.len(), 2),
        d => panic!("{d:?}"),
    }
}

#[test]
fn layout_of_nested_matches() {
    let ds = parse(
        "def f (x y : Nat) : Nat :=
  match x with
  | 0 =>
    match y with
    | 0 => 1
    | _ => 2
  | _ => 3
def g := 1
",
    );
    assert_eq!(ds.len(), 2);
    let Decl::Def {
        body: DefBody::Expr(e),
        ..
    } = &ds[0]
    else {
        panic!()
    };
    assert_eq!(count_arms(e), 2);
    let ExprKind::Match(_, _, arms) = &e.kind else {
        panic!()
    };
    assert_eq!(count_arms(&arms[0].rhs), 2);
}

#[test]
fn let_layout() {
    let ds = parse(
        "def f (x : Nat) : Nat :=
  let y := g x
    x
  h y
",
    );
    let Decl::Def {
        body: DefBody::Expr(e),
        ..
    } = &ds[0]
    else {
        panic!()
    };
    let ExprKind::Let(_, _, _, v, b) = &e.kind else {
        panic!("{e:?}")
    };
    assert!(matches!(&v.kind, ExprKind::App(_, args) if args.len() == 2));
    assert!(matches!(&b.kind, ExprKind::App(_, args) if args.len() == 1));
}

#[test]
fn do_blocks() {
    let ds = parse(
        "def main : IO Unit := do
  let x := 1
  let mut y := 2
  y := y + x
  if y > 2 then
    IO.println \"big\"
  else
    IO.println \"small\"
  for i in [1, 2, 3] do
    IO.println s!\"i = {i}\"
  match x with
  | 0 => pure ()
  | _ => IO.println \"x\"
  return ()
",
    );
    let Decl::Def {
        body: DefBody::Expr(e),
        ..
    } = &ds[0]
    else {
        panic!()
    };
    let ExprKind::Do(stmts) = &e.kind else {
        panic!("{e:?}")
    };
    assert_eq!(stmts.len(), 7, "{stmts:#?}");
    assert!(matches!(&stmts[3], DoStmt::If { els: Some(_), .. }));
    assert!(matches!(&stmts[5], DoStmt::Match { arms, .. } if arms.len() == 2));
}

#[test]
fn operators_and_binders() {
    let ds = parse(
        "def f : (n : Nat) → {m : Nat} → [Add α] → n + m * 2 = 3 ∧ ¬ False → Nat := fun _ => 0\n",
    );
    let Decl::Def { ty: Some(t), .. } = &ds[0] else {
        panic!()
    };
    assert!(matches!(&t.kind, ExprKind::Pi(..)));
}

#[test]
fn errors_have_positions() {
    let e = parse_file("def f : Nat :=\n").unwrap_err();
    assert_eq!(e.pos.line, 2);
    let e = parse_file("def f := (1 +\n").unwrap_err();
    assert!(e.msg.contains("expected"));
}
