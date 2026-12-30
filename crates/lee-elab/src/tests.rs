use crate::Elaborator;

fn ok(src: &str) -> Elaborator {
    let mut e = Elaborator::new();
    if let Err(d) = e.elab_file("test.lee", src) {
        panic!("{d}\n--- source ---\n{src}");
    }
    e
}

fn fails(src: &str, msg: &str) {
    let mut e = Elaborator::new();
    match e.elab_file("test.lee", src) {
        Ok(()) => panic!("accepted:\n{src}"),
        Err(d) => assert!(
            d.msg.contains(msg),
            "error `{}` does not contain `{msg}`",
            d.msg
        ),
    }
}

#[test]
fn prelude_elaborates() {
    let e = Elaborator::new();
    assert!(e.env().get("List.map").is_some());
    assert!(e.env().get("Nat.brecOn").is_some());
}

/// Startup cost: `cargo test --release -p lee-elab prelude_bench -- --ignored`
/// builds the prelude many times, for a profiler.
#[test]
#[ignore]
fn prelude_bench() {
    let n: usize = std::env::var("LEE_BENCH_N")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(30);
    let t = std::time::Instant::now();
    for _ in 0..n {
        std::hint::black_box(Elaborator::new());
    }
    eprintln!("prelude: {:?} each", t.elapsed() / n as u32);
}

#[test]
fn core_output_rechecks() {
    let e = ok("theorem t : 2 + 2 = 4 := rfl\n");
    let text = e.core_text(true);
    let mut env = lee_core::prelude::environment();
    for c in lee_core::syntax::parse_file(&text).unwrap() {
        if let Err(err) = lee_core::add_command(&mut env, &c) {
            panic!("{}: {}", c.name(), err.msg);
        }
    }
    // Deterministic.
    assert_eq!(text, ok("theorem t : 2 + 2 = 4 := rfl\n").core_text(true));
}

#[test]
fn structural_recursion() {
    ok("def double : Nat → Nat\n  | 0 => 0\n  | n + 1 => double n + 2\n\ntheorem d3 : double 3 = 6 unfolding double := rfl\n");
    ok("def fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib n + fib (n + 1)\n\ntheorem f10 : fib 10 = 55 unfolding fib := rfl\n");
}

#[test]
fn rejects() {
    fails("def f (n : Nat) : Nat := f n\n", "structural");
    fails("theorem bad : 1 = 2 := rfl\n", "mismatch");
    fails("def g : Nat → Nat\n  | 0 => 1\n", "missing cases");
}
