//! `lee new`, then `lee check`, `lee run` and `lee build` without a file,
//! inside the project (from a subdirectory too), with a module of the
//! project imported by the main file.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn lee(dir: &Path, args: &[&str]) -> Output {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    Command::new(env!("CARGO_BIN_EXE_lee"))
        .args(args)
        .current_dir(dir)
        .env("LEE_PATH", root.join("lib"))
        .env("LEE_HOME", &root)
        .output()
        .expect("run lee")
}

fn ok(o: &Output) -> String {
    assert!(
        o.status.success(),
        "lee failed:\n{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn scratch(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("lee-project-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

#[test]
fn new_check_run_build() {
    let tmp = scratch("new");
    ok(&lee(&tmp, &["new", "hello"]));
    let p = tmp.join("hello");
    assert!(p.join("lee.toml").is_file() && p.join("src/Main.lee").is_file());
    assert_eq!(ok(&lee(&p, &["run"])), "Hello from hello!\n");
    // A second module, imported from the main file.
    std::fs::create_dir_all(p.join("src/Util")).unwrap();
    std::fs::write(
        p.join("src/Util/Math.lee"),
        "def twice (n : Nat) : Nat := 2 * n\n",
    )
    .unwrap();
    std::fs::write(
        p.join("src/Main.lee"),
        "import Util.Math\n\ndef main : IO Unit := do\n  let args ← IO.getArgs\n  \
         IO.println s!\"{twice 21} {args}\"\n",
    )
    .unwrap();
    assert!(ok(&lee(&p, &["check"])).starts_with("ok:"));
    assert_eq!(
        ok(&lee(&p.join("src"), &["run", "--", "a", "b"])),
        "42 [a, b]\n"
    );
    // `build` needs a C compiler.
    if Command::new("cc").arg("--version").output().is_ok() {
        ok(&lee(&p, &["build"]));
        let out = Command::new(p.join("build/hello"))
            .arg("x")
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&out.stdout), "42 [x]\n");
    }
    // Errors: an existing directory, a bad name, no project.
    assert!(!lee(&tmp, &["new", "hello"]).status.success());
    assert!(!lee(&tmp, &["new", "9lives"]).status.success());
    let none = lee(&tmp, &["run"]);
    assert_eq!(none.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&none.stderr).contains("lee.toml"));
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn init_here() {
    let tmp = scratch("init").join("proj-init");
    std::fs::create_dir_all(&tmp).unwrap();
    ok(&lee(&tmp, &["init"]));
    assert!(std::fs::read_to_string(tmp.join("lee.toml"))
        .unwrap()
        .contains("name = \"proj-init\""));
    assert_eq!(ok(&lee(&tmp, &["run"])), "Hello from proj-init!\n");
    // Not twice.
    assert!(!lee(&tmp, &["init"]).status.success());
    let _ = std::fs::remove_dir_all(tmp.parent().unwrap());
}

/// A copy of `lee` outside the repository, with no `LEE_HOME` or
/// `LEE_PATH`, unpacks its embedded standard library and runtime into
/// `LEE_DATA_DIR` and uses them.
#[test]
fn standalone() {
    let tmp = scratch("standalone");
    let exe = tmp.join("lee");
    std::fs::copy(env!("CARGO_BIN_EXE_lee"), &exe).unwrap();
    let data = tmp.join("data");
    let run = |dir: &Path, args: &[&str]| {
        Command::new(&exe)
            .args(args)
            .current_dir(dir)
            .env_remove("LEE_HOME")
            .env_remove("LEE_PATH")
            .env("LEE_DATA_DIR", &data)
            .output()
            .expect("run lee")
    };
    let env = ok(&run(&tmp, &["env"]));
    assert!(env.contains("unpacked from the lee executable"), "{env}");
    ok(&run(&tmp, &["new", "demo"]));
    let p = tmp.join("demo");
    std::fs::write(
        p.join("src/Main.lee"),
        "import Std.HashMap\n\ndef main : IO Unit := IO.println s!\"{(2 : Nat) + 3}\"\n",
    )
    .unwrap();
    assert_eq!(ok(&run(&p, &["run"])), "5\n");
    // Unpacked once: a second run finds the toolchain complete.
    let tc: Vec<_> = std::fs::read_dir(data.join("toolchains"))
        .unwrap()
        .collect();
    assert_eq!(tc.len(), 1);
    assert_eq!(ok(&run(&p, &["run"])), "5\n");
    let _ = std::fs::remove_dir_all(&tmp);
}

/// The trusted cache (doc/trust.md): a second run takes definitions from
/// it (same output); a changed import changes the key; a garbage entry is
/// elaborated afresh; a tampered one is believed, except under
/// `LEE_RECHECK=1`.
#[test]
fn def_cache() {
    let tmp = scratch("defcache");
    let cache = tmp.join("cache");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let run_with = |file: &str, recheck: bool| {
        let mut c = Command::new(env!("CARGO_BIN_EXE_lee"));
        c.args(["run", file])
            .current_dir(&tmp)
            .env("LEE_PATH", root.join("lib"))
            .env("LEE_CACHE_DIR", &cache)
            .env("LEE_CACHE_STATS", "1");
        if recheck {
            c.env("LEE_RECHECK", "1");
        }
        c.output().expect("run lee")
    };
    let run = |file: &str| run_with(file, false);
    let hits = |o: &Output| {
        let e = String::from_utf8_lossy(&o.stderr);
        let l = e.lines().find(|l| l.starts_with("cache: ")).unwrap_or("");
        l.split_whitespace()
            .nth(1)
            .unwrap_or("0")
            .parse::<usize>()
            .unwrap()
    };
    std::fs::write(
        tmp.join("D.lee"),
        "def g : Nat → Nat\n  | 0 => 1\n  | n + 1 => 2 * g n\n\ndef h (n : Nat) : Nat := g n + 1\n",
    )
    .unwrap();
    std::fs::write(
        tmp.join("u.lee"),
        "import D\n\ndef main : IO Unit := IO.println (toString (h 10))\n",
    )
    .unwrap();
    let first = run("u.lee");
    assert_eq!(ok(&first), "1025\n");
    let second = run("u.lee");
    assert_eq!(ok(&second), "1025\n");
    assert!(
        hits(&second) >= hits(&first) + 3,
        "no hits for g, h and main"
    );
    // A changed import: a new key, so the new definition.
    std::fs::write(
        tmp.join("D.lee"),
        "def g : Nat → Nat\n  | 0 => 1\n  | n + 1 => 3 * g n\n\ndef h (n : Nat) : Nat := g n + 1\n",
    )
    .unwrap();
    assert_eq!(ok(&run("u.lee")), "59050\n");
    // Garbage: elaborated afresh.
    for p in entries_of(&cache, "g") {
        std::fs::write(&p, "garbage").unwrap();
    }
    assert_eq!(ok(&run("u.lee")), "59050\n");
    // The cache is trusted (doc/trust.md, rule 4): an entry for `h` with
    // another value of its type is taken as it is. `LEE_RECHECK=1` reads no
    // such entry.
    for p in entries_of(&cache, "h") {
        std::fs::write(&p, "def h : (n : Nat) → Nat :=\n  fun (n : Nat) => 7\n").unwrap();
    }
    assert_eq!(ok(&run("u.lee")), "7\n");
    assert_eq!(ok(&run_with("u.lee", true)), "59050\n");
    let _ = std::fs::remove_dir_all(&tmp);
}

/// `partial def` and `opaque` come from the cache too, with their runtime
/// bodies: the second run prints the same.
#[test]
fn partial_cache() {
    let tmp = scratch("partialcache");
    let cache = tmp.join("cache");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_lee"))
            .args(["run", "p.lee"])
            .current_dir(&tmp)
            .env("LEE_PATH", root.join("lib"))
            .env("LEE_CACHE_DIR", &cache)
            .env("LEE_CACHE_STATS", "1")
            .output()
            .expect("run lee")
    };
    std::fs::write(
        tmp.join("p.lee"),
        "partial def collatz (n steps : Nat) : Nat :=\n  if n ≤ 1 then steps\n  else if n % 2 = 0 then collatz (n / 2) (steps + 1)\n  else collatz (3 * n + 1) (steps + 1)\n\nopaque seed : Nat := 27\n\ndef main : IO Unit := IO.println (toString (collatz 27 0))\n",
    )
    .unwrap();
    assert_eq!(ok(&run()), "111\n");
    let second = run();
    assert_eq!(ok(&second), "111\n");
    let e = String::from_utf8_lossy(&second.stderr);
    assert!(e.contains(", 0 stored"), "everything from the cache: {e}");
    let _ = std::fs::remove_dir_all(&tmp);
}

/// The proof cache: a second check takes proofs from it; a cached proof
/// the kernel refuses, or a corrupt entry, is elaborated afresh; a changed
/// definition is noticed.
#[test]
fn proof_cache() {
    let tmp = scratch("cache");
    let cache = tmp.join("cache");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let check = |file: &str| {
        Command::new(env!("CARGO_BIN_EXE_lee"))
            .args(["check", file])
            .current_dir(&tmp)
            .env("LEE_PATH", root.join("lib"))
            .env("LEE_CACHE_DIR", &cache)
            .env("LEE_CACHE_STATS", "1")
            .output()
            .expect("run lee")
    };
    let hits = |o: &Output| {
        let e = String::from_utf8_lossy(&o.stderr);
        let l = e.lines().find(|l| l.starts_with("cache: ")).unwrap_or("");
        l.split_whitespace()
            .nth(1)
            .unwrap_or("0")
            .parse::<usize>()
            .unwrap()
    };
    std::fs::write(
        tmp.join("t.lee"),
        "theorem a : 2 + 2 = 4 := by decide\n\ntheorem b : 3 + 3 = 6 := by decide\n",
    )
    .unwrap();
    let first = check("t.lee");
    ok(&first);
    let second = check("t.lee");
    ok(&second);
    assert!(hits(&second) >= hits(&first) + 2, "no hits for a and b");
    // b's entries: a's entry renamed (a proof of `2 + 2 = 4`); a's: garbage.
    // Under `LEE_RECHECK=1` only proofs come from the cache, checked
    // against statements elaborated afresh: both are elaborated again.
    let a_entry = entries_of(&cache, "a")
        .into_iter()
        .map(|p| std::fs::read(p).unwrap())
        .find(|b| b.starts_with(b"LEEC"))
        .unwrap();
    let at = a_entry.windows(2).position(|w| w == b"\x01a").unwrap();
    let mut as_b = a_entry.clone();
    as_b[at + 1] = b'b';
    for p in entries_of(&cache, "b") {
        std::fs::write(&p, &as_b).unwrap();
    }
    for p in entries_of(&cache, "a") {
        std::fs::write(&p, "garbage").unwrap();
    }
    let o = Command::new(env!("CARGO_BIN_EXE_lee"))
        .args(["check", "t.lee"])
        .current_dir(&tmp)
        .env("LEE_PATH", root.join("lib"))
        .env("LEE_CACHE_DIR", &cache)
        .env("LEE_RECHECK", "1")
        .output()
        .expect("run lee");
    ok(&o);
    ok(&check("t.lee"));
    // The statement reads the same but means something else now.
    std::fs::write(tmp.join("D.lee"), "def f (n : Nat) : Nat := n\n").unwrap();
    std::fs::write(
        tmp.join("u.lee"),
        "import D\n\ntheorem c : f 2 = 2 := by unfold f; rfl\n",
    )
    .unwrap();
    ok(&check("u.lee"));
    std::fs::write(tmp.join("D.lee"), "def f (n : Nat) : Nat := n + 1\n").unwrap();
    assert_eq!(check("u.lee").status.code(), Some(1));
    // `lee cache stats` and `prune`: nothing is old enough at 30 days,
    // everything at 0.
    let cache_cmd = |args: &[&str]| {
        let o = Command::new(env!("CARGO_BIN_EXE_lee"))
            .args(args)
            .current_dir(&tmp)
            .env("LEE_CACHE_DIR", &cache)
            .output()
            .expect("run lee");
        ok(&o)
    };
    let n = walk(&cache.join("proofs")).len();
    assert!(cache_cmd(&["cache", "stats"]).contains(&format!("entries      {n}")));
    assert!(cache_cmd(&["cache", "prune"]).starts_with("removed 0 "));
    assert!(cache_cmd(&["cache", "prune", "--days", "0"]).starts_with(&format!("removed {n} ")));
    assert!(cache_cmd(&["cache", "stats"]).contains("entries      0"));
    let _ = std::fs::remove_dir_all(&tmp);
}

/// The cache entries of declaration `name`: binary ones (`LEEC`, then the
/// name table, whose first name is the declaration's) and text ones.
fn entries_of(cache: &Path, name: &str) -> Vec<PathBuf> {
    fn varint(b: &[u8], i: &mut usize) -> Option<usize> {
        let mut n = 0usize;
        for shift in (0..35).step_by(7) {
            let x = *b.get(*i)?;
            *i += 1;
            n |= ((x & 0x7f) as usize) << shift;
            if x & 0x80 == 0 {
                return Some(n);
            }
        }
        None
    }
    let first_name = |b: &[u8]| -> Option<String> {
        let mut i = 5;
        if !b.starts_with(b"LEEC") {
            let t = std::str::from_utf8(b).ok()?;
            let w: Vec<&str> = t.split_whitespace().take(2).collect();
            return Some(w.get(1)?.split(".{").next()?.to_string());
        }
        varint(b, &mut i)?;
        varint(b, &mut i)?;
        let n = varint(b, &mut i)?;
        Some(String::from_utf8(b.get(i..i + n)?.to_vec()).ok()?)
    };
    walk(&cache.join("proofs"))
        .into_iter()
        .filter(|p| first_name(&std::fs::read(p).unwrap()).as_deref() == Some(name))
        .collect()
}

fn walk(d: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for e in std::fs::read_dir(d).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            out.extend(walk(&p));
        } else {
            out.push(p);
        }
    }
    out
}

/// `lee test`: the template's test passes; a test of the project's own
/// module, an expected error, a wrong expectation (with its diff), and a
/// filter.
#[test]
fn lee_test() {
    let tmp = scratch("test");
    ok(&lee(&tmp, &["new", "demo"]));
    let p = tmp.join("demo");
    assert!(ok(&lee(&p, &["test"])).contains("1 passed; 0 failed"));
    std::fs::create_dir_all(p.join("src/Util")).unwrap();
    std::fs::write(
        p.join("src/Util/Math.lee"),
        "def twice (n : Nat) : Nat := 2 * n\n",
    )
    .unwrap();
    std::fs::write(
        p.join("tests/Math.lee"),
        "import Util.Math\n\n#eval twice 5\n-- expect: 10\n",
    )
    .unwrap();
    std::fs::write(
        p.join("tests/Bad.lee"),
        "theorem bad : 1 = 2 := rfl\n-- error: type mismatch\n",
    )
    .unwrap();
    assert!(ok(&lee(&p, &["test"])).contains("3 passed; 0 failed"));
    std::fs::write(p.join("tests/Wrong.lee"), "#eval 1 + 1\n-- expect: 3\n").unwrap();
    let o = lee(&p, &["test"]);
    assert_eq!(o.status.code(), Some(1));
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(out.contains("- 3\n+ 2"), "{out}");
    assert!(out.contains("3 passed; 1 failed"), "{out}");
    assert!(ok(&lee(&p, &["test", "Math"])).contains("1 passed; 0 failed"));
    let _ = std::fs::remove_dir_all(&tmp);
}

/// Dependencies: a path library that depends on another one, a git
/// library at a tag (kept in lee.lock, moved by `lee update`), `tree`,
/// `remove`.
/// `import Greet` is `Greet.lee`, not a `greet.lee` that is found first where
/// case does not count (macOS; elsewhere this holds anyway).
#[test]
fn module_names_match_case() {
    let tmp = scratch("case");
    ok(&lee(&tmp, &["new", "p"]));
    let p = tmp.join("p");
    std::fs::write(p.join("src/Greet.lee"), "def greet : String := \"hello\"\n").unwrap();
    std::fs::create_dir_all(p.join("tests")).unwrap();
    std::fs::write(
        p.join("tests/greet.lee"),
        "import Greet\n\ndef main : IO Unit := IO.println greet\n\n-- expect: hello\n",
    )
    .unwrap();
    ok(&lee(&p, &["test"]));
    // A module spelled another way is not there, as on Linux.
    std::fs::write(
        p.join("src/Main.lee"),
        "import greet\n\ndef main : IO Unit := IO.println greet\n",
    )
    .unwrap();
    let o = lee(&p, &["check"]);
    assert!(!o.status.success());
    assert!(String::from_utf8_lossy(&o.stderr).contains("cannot find module `greet`"));
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn dependencies() {
    let tmp = scratch("deps");
    let data = tmp.join("data");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let lee = |dir: &Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_lee"))
            .args(args)
            .current_dir(dir)
            .env("LEE_PATH", root.join("lib"))
            .env("LEE_HOME", &root)
            .env("LEE_DATA_DIR", &data)
            .output()
            .expect("run lee")
    };
    let write = |p: PathBuf, s: &str| {
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, s).unwrap()
    };
    ok(&lee(&tmp, &["new", "--lib", "base"]));
    write(tmp.join("base/src/Lib.lee"), "def one : Nat := 1\n");
    ok(&lee(&tmp, &["new", "--lib", "mid"]));
    ok(&lee(
        &tmp.join("mid"),
        &["add", "base", "--path", "../base"],
    ));
    write(
        tmp.join("mid/src/Lib.lee"),
        "import base\n\ndef two : Nat := one + one\n",
    );
    write(
        tmp.join("mid/src/Extra/Three.lee"),
        "def three : Nat := 3\n",
    );
    ok(&lee(&tmp, &["new", "app"]));
    let app = tmp.join("app");
    ok(&lee(&app, &["add", "mid", "--path", "../mid"]));
    write(
        app.join("src/Main.lee"),
        "import mid\nimport mid.Extra.Three\n\ndef main : IO Unit := IO.println s!\"{two} {three}\"\n",
    );
    assert_eq!(ok(&lee(&app, &["run"])), "2 3\n");
    let tree = ok(&lee(&app, &["tree"]));
    assert!(
        tree.contains("  mid ") && tree.contains("    base "),
        "{tree}"
    );
    // A git library: v1 is tagged, v2 is newer.
    let git = |dir: &Path, args: &[&str]| {
        Command::new("git")
            .args(["-c", "user.email=t@t", "-c", "user.name=t"])
            .args(args)
            .current_dir(dir)
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
    };
    if git(&tmp, &["--version"]) {
        ok(&lee(&tmp, &["new", "--lib", "gl"]));
        let gl = tmp.join("gl");
        write(gl.join("src/Lib.lee"), "def ver : String := \"v1\"\n");
        assert!(git(&gl, &["init", "-q"]) && git(&gl, &["add", "-A"]));
        assert!(git(&gl, &["commit", "-qm", "v1"]) && git(&gl, &["tag", "v1"]));
        write(gl.join("src/Lib.lee"), "def ver : String := \"v2\"\n");
        assert!(git(&gl, &["commit", "-qam", "v2"]));
        let url = gl.to_string_lossy().into_owned();
        ok(&lee(&app, &["add", "gl", "--git", &url, "--tag", "v1"]));
        assert!(std::fs::read_to_string(app.join("lee.lock"))
            .unwrap()
            .contains("name = \"gl\""));
        write(
            app.join("src/Main.lee"),
            "import mid\nimport gl\n\ndef main : IO Unit := IO.println s!\"{two} {ver}\"\n",
        );
        assert_eq!(ok(&lee(&app, &["run"])), "2 v1\n");
        // Without a tag: the lock keeps v1 until `lee update`.
        let toml = std::fs::read_to_string(app.join("lee.toml")).unwrap();
        std::fs::write(app.join("lee.toml"), toml.replace(", tag = \"v1\"", "")).unwrap();
        assert_eq!(ok(&lee(&app, &["run"])), "2 v1\n");
        ok(&lee(&app, &["update", "gl"]));
        assert_eq!(ok(&lee(&app, &["run"])), "2 v2\n");
        ok(&lee(&app, &["remove", "gl"]));
        assert!(!app.join("lee.lock").exists());
    }
    // Errors leave lee.toml as it was.
    let before = std::fs::read_to_string(app.join("lee.toml")).unwrap();
    assert!(!lee(&app, &["add", "nope", "--path", "../nope"])
        .status
        .success());
    assert!(!lee(&app, &["add", "bad-name", "--path", "../base"])
        .status
        .success());
    assert_eq!(
        std::fs::read_to_string(app.join("lee.toml")).unwrap(),
        before
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

/// `lee fmt --check` fails on an unformatted project and changes nothing;
/// `lee fmt` formats it; then `--check` passes and the project still runs.
#[test]
fn fmt_check() {
    let tmp = scratch("fmt");
    ok(&lee(&tmp, &["new", "demo"]));
    let p = tmp.join("demo");
    let main = p.join("src/Main.lee");
    let messy = "def two:Nat:=2   \n\n\n\ndef main : IO Unit :=\n  IO.println s!\"{two}\"";
    std::fs::write(&main, messy).unwrap();
    assert_eq!(lee(&p, &["fmt", "--check"]).status.code(), Some(1));
    assert_eq!(std::fs::read_to_string(&main).unwrap(), messy);
    ok(&lee(&p, &["fmt"]));
    assert_eq!(
        std::fs::read_to_string(&main).unwrap(),
        "def two:Nat := 2\n\ndef main : IO Unit :=\n  IO.println s!\"{two}\"\n"
    );
    ok(&lee(&p, &["fmt", "--check"]));
    assert_eq!(ok(&lee(&p, &["run"])), "2\n");
    let _ = std::fs::remove_dir_all(&tmp);
}

/// `lee doc`: one page per module of the project, with types and doc
/// comments, and an index with every name.
#[test]
fn lee_doc() {
    let tmp = scratch("doc");
    ok(&lee(&tmp, &["new", "--lib", "shapes"]));
    let p = tmp.join("shapes");
    std::fs::create_dir_all(p.join("src/Geo")).unwrap();
    std::fs::write(
        p.join("src/Geo/Area.lee"),
        "/-! Areas of **shapes**. -/\n\n/-- A shape. -/\ninductive Shape where\n  | square (side : Nat)\n\n\
         /-- The area of `s`. -/\ndef area : Shape → Nat\n  | .square a => a * a\n\n\
         structure Point where\n  x : Nat\n",
    )
    .unwrap();
    std::fs::write(
        p.join("src/Lib.lee"),
        "-- Doubling and halving.\nimport Geo.Area\n\n/-- Twice `n`. -/\ndef double (n : Nat) : Nat := 2 * n\n\n\
         -- Half of `n`,\n-- rounded down.\ndef half (n : Nat) : Nat := n / 2\n",
    )
    .unwrap();
    assert!(ok(&lee(&p, &["doc"])).contains("in 2 modules"));
    let page = std::fs::read_to_string(p.join("build/doc/Geo.Area.html")).unwrap();
    for want in [
        "<strong>shapes</strong>",
        "A shape.",
        "The area of <code>s</code>.",
        "Shape → Nat",
        "Shape.square : Nat → Shape",
        ">structure</span>",
        ">field</span>",
    ] {
        assert!(page.contains(want), "lacks {want}:\n{page}");
    }
    let index = std::fs::read_to_string(p.join("build/doc/index.html")).unwrap();
    assert!(index.contains("Geo.Area.html#area") && index.contains("Lib.html#double"));
    // `--` comments document the module and the declaration under them.
    let lib = std::fs::read_to_string(p.join("build/doc/Lib.html")).unwrap();
    for want in [
        "Doubling and halving.",
        "Half of <code>n</code>, rounded down.",
    ] {
        assert!(lib.contains(want), "lacks {want}:\n{lib}");
    }
    let _ = std::fs::remove_dir_all(&tmp);
}

/// `lee publish` to a registry file, `lee search`, and `lee add NAME` from
/// the registry: the package's git tag `vVERSION`.
#[test]
fn registry() {
    let tmp = scratch("registry");
    let data = tmp.join("data");
    let index = tmp.join("index.toml");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let lee = |dir: &Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_lee"))
            .args(args)
            .current_dir(dir)
            .env("LEE_PATH", root.join("lib"))
            .env("LEE_HOME", &root)
            .env("LEE_DATA_DIR", &data)
            .env("LEE_REGISTRY", &index)
            .output()
            .expect("run lee")
    };
    let git = |dir: &Path, args: &[&str]| {
        let o = Command::new("git")
            .args(["-c", "user.email=t@t", "-c", "user.name=t"])
            .args(args)
            .current_dir(dir)
            .output()
            .expect("git");
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    };
    // The package, with a bare repository as `origin`.
    git(&tmp, &["init", "-q", "--bare", "shapes.git"]);
    ok(&lee(&tmp, &["new", "--lib", "shapes"]));
    let pkg = tmp.join("shapes");
    let lib = std::fs::read_to_string(pkg.join("src/Lib.lee")).unwrap();
    std::fs::write(
        pkg.join("src/Lib.lee"),
        lib + "\ndef sq (n : Nat) : Nat := n * n\n",
    )
    .unwrap();
    let toml = std::fs::read_to_string(pkg.join("lee.toml")).unwrap();
    // No description yet: refused.
    git(&pkg, &["init", "-q"]);
    git(&pkg, &["add", "-A"]);
    git(&pkg, &["commit", "-qm", "v0.1.0"]);
    git(
        &pkg,
        &[
            "remote",
            "add",
            "origin",
            tmp.join("shapes.git").to_str().unwrap(),
        ],
    );
    let o = lee(&pkg, &["publish"]);
    assert!(
        !o.status.success() && String::from_utf8_lossy(&o.stderr).contains("description"),
        "{}",
        String::from_utf8_lossy(&o.stderr)
    );
    std::fs::write(
        pkg.join("lee.toml"),
        toml.replace(
            "[package]\n",
            "[package]\ndescription = \"Squares of numbers\"\n",
        ),
    )
    .unwrap();
    git(&pkg, &["commit", "-qam", "description"]);
    let dry = ok(&lee(&pkg, &["publish", "--dry-run"]));
    assert!(dry.contains("ready to publish") && !index.exists(), "{dry}");
    assert!(ok(&lee(&pkg, &["publish"])).contains("published shapes 0.1.0"));
    // The same version again: refused.
    let o = lee(&pkg, &["publish"]);
    assert!(String::from_utf8_lossy(&o.stderr).contains("already published"));
    let found = ok(&lee(&tmp, &["search", "square"]));
    assert!(
        found.contains("shapes") && found.contains("0.1.0"),
        "{found}"
    );
    // An application uses it by name.
    ok(&lee(&tmp, &["new", "app"]));
    let app = tmp.join("app");
    ok(&lee(&app, &["add", "shapes"]));
    let manifest = std::fs::read_to_string(app.join("lee.toml")).unwrap();
    assert!(manifest.contains("tag = \"v0.1.0\""), "{manifest}");
    std::fs::write(
        app.join("src/Main.lee"),
        "import shapes\n\ndef main : IO Unit := IO.println s!\"{sq 7}\"\n",
    )
    .unwrap();
    assert_eq!(ok(&lee(&app, &["run"])), "49\n");
    let o = lee(&app, &["add", "nothing"]);
    assert!(String::from_utf8_lossy(&o.stderr).contains("no package `nothing`"));
    let _ = std::fs::remove_dir_all(&tmp);
}

/// `IO.exit` ends the program with its code, after what it printed;
/// `IO.ofExcept` reports an error on standard error and exits with 1. On the
/// VM and natively.
#[test]
fn exit_codes() {
    let tmp = scratch("exit");
    std::fs::write(
        tmp.join("e.lee"),
        "def main : IO Unit := do\n  IO.println \"before\"\n  IO.exit 3\n  IO.println \"after\"\n",
    )
    .unwrap();
    std::fs::write(
        tmp.join("o.lee"),
        "def main : IO Unit := do\n  let s ← IO.ofExcept (← IO.FS.readFile \"no-such-file\")\n  IO.println s\n",
    )
    .unwrap();
    let native = Command::new("cc").arg("--version").output().is_ok();
    for (file, code, out, err) in [
        ("e.lee", 3, "before\n", ""),
        ("o.lee", 1, "", "error: cannot read no-such-file: "),
    ] {
        let vm = lee(&tmp, &["run", file]);
        assert_eq!(vm.status.code(), Some(code), "{file} on the VM");
        assert_eq!(String::from_utf8_lossy(&vm.stdout), out);
        assert!(String::from_utf8_lossy(&vm.stderr).starts_with(err));
        if native {
            ok(&lee(&tmp, &["build", "-o", "prog", file]));
            let o = Command::new(tmp.join("prog"))
                .current_dir(&tmp)
                .output()
                .unwrap();
            assert_eq!(o.status.code(), Some(code), "{file} natively");
            assert_eq!(String::from_utf8_lossy(&o.stdout), out);
            assert!(String::from_utf8_lossy(&o.stderr).starts_with(err));
        }
    }
    let _ = std::fs::remove_dir_all(&tmp);
}

/// `[ffi]` in a dependency's `lee.toml`: its C code comes along to
/// `lee build` and `lee run` of a project that depends on it, and its
/// `lee_platform_main` takes the process main thread.
#[test]
fn ffi_from_dependency() {
    if Command::new("cc").arg("--version").output().is_err() {
        return;
    }
    let tmp = scratch("ffi");
    ok(&lee(&tmp, &["new", "--lib", "mtlib"]));
    ok(&lee(&tmp, &["new", "app"]));
    let lib = tmp.join("mtlib");
    std::fs::create_dir_all(lib.join("native")).unwrap();
    let c = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/ffi/main_thread.c");
    std::fs::copy(c, lib.join("native/hook.c")).unwrap();
    let toml = std::fs::read_to_string(lib.join("lee.toml")).unwrap();
    std::fs::write(
        lib.join("lee.toml"),
        toml + "\n[ffi]\nbuild = [\"native/hook.c\"]\nrun = [\"native/hook.c\"]\n",
    )
    .unwrap();
    std::fs::write(
        lib.join("src/Lib.lee"),
        "@[extern_c \"lee_test_hook_on_main\"]\nopaque hookOnMain : IO UInt64\n",
    )
    .unwrap();
    let app = tmp.join("app");
    ok(&lee(&app, &["add", "mtlib", "--path", "../mtlib"]));
    std::fs::write(
        app.join("src/Main.lee"),
        "import mtlib\n\ndef main : IO Unit := do\n  IO.println s!\"hook on main: {(← hookOnMain).toNat}\"\n",
    )
    .unwrap();
    assert_eq!(ok(&lee(&app, &["run"])), "hook on main: 1\n");
    ok(&lee(&app, &["build"]));
    let out = Command::new(app.join("build/app")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), "hook on main: 1\n");
    // The backend on the VM, as the first `lee build` after an installation
    // runs it, does without the project's hook: it would end the process
    // with status 0 and nothing built.
    std::fs::remove_file(app.join("build/app")).unwrap();
    let vm = Command::new(env!("CARGO_BIN_EXE_lee"))
        .arg("build")
        .current_dir(&app)
        .env("LEE_VM_BACKEND", "1")
        .output()
        .unwrap();
    ok(&vm);
    assert!(app.join("build/app").is_file());
    // A key `[ffi]` does not know.
    std::fs::write(
        app.join("lee.toml"),
        "[package]\nname = \"app\"\n\n[ffi]\nlink = [\"x\"]\n",
    )
    .unwrap();
    let bad = lee(&app, &["check"]);
    assert!(String::from_utf8_lossy(&bad.stderr).contains("unknown key `link`"));
    let _ = std::fs::remove_dir_all(&tmp);
}

/// Notebooks: `lee run --eval-from LINE` runs only the `#eval`s from that
/// line on, with the earlier definitions in scope; `--eval-last` only the
/// last one.
#[test]
fn eval_from() {
    let tmp = scratch("evalfrom");
    std::fs::write(
        tmp.join("nb.lee"),
        "def sq (n : Nat) : Nat := n * n\n#eval sq 7\n\ndef sq2 (n : Nat) : Nat := sq n + 0\n#eval sq2 12\n",
    )
    .unwrap();
    assert_eq!(ok(&lee(&tmp, &["run", "nb.lee"])), "49\n144\n");
    assert_eq!(
        ok(&lee(&tmp, &["run", "--eval-from", "4", "nb.lee"])),
        "144\n"
    );
    assert_eq!(ok(&lee(&tmp, &["run", "--eval-last", "nb.lee"])), "144\n");
    assert_eq!(
        ok(&lee(&tmp, &["run", "--eval-from", "1", "nb.lee"])),
        "49\n144\n"
    );
    let o = lee(&tmp, &["run", "--eval-from", "x", "nb.lee"]);
    assert_eq!(o.status.code(), Some(2));
    // `main` runs only from the cell that defines it on.
    std::fs::write(
        tmp.join("nb2.lee"),
        "def sq (n : Nat) : Nat := n * n\n#eval sq 7\n\ndef main : IO Unit := IO.println \"hi\"\n\ndef sq2 (n : Nat) : Nat := sq n + 0\n#eval sq2 12\n",
    )
    .unwrap();
    assert_eq!(ok(&lee(&tmp, &["run", "nb2.lee"])), "49\n144\nhi\n");
    assert_eq!(
        ok(&lee(&tmp, &["run", "--eval-from", "4", "nb2.lee"])),
        "144\nhi\n"
    );
    assert_eq!(
        ok(&lee(&tmp, &["run", "--eval-from", "6", "nb2.lee"])),
        "144\n"
    );
    assert_eq!(ok(&lee(&tmp, &["run", "--eval-last", "nb2.lee"])), "144\n");
}

/// `lee check --all-errors` reports every failed declaration (leemath #40).
#[test]
fn all_errors() {
    let tmp = scratch("allerrors");
    std::fs::write(
        tmp.join("e.lee"),
        "theorem a1 : 1 + 1 = 3 := rfl\n\ntheorem ok : 1 + 1 = 2 := rfl\n\ntheorem a2 : 2 + 2 = 5 := rfl\n",
    )
    .unwrap();
    let one = lee(&tmp, &["check", "e.lee"]);
    assert_eq!(one.status.code(), Some(1));
    assert_eq!(
        String::from_utf8_lossy(&one.stderr)
            .matches(": error:")
            .count(),
        1
    );
    let all = lee(&tmp, &["check", "--all-errors", "e.lee"]);
    assert_eq!(all.status.code(), Some(1));
    let err = String::from_utf8_lossy(&all.stderr);
    assert_eq!(err.matches(": error:").count(), 2, "{err}");
    assert!(
        err.contains("e.lee:1:") && err.contains("e.lee:5:"),
        "{err}"
    );
}

/// A use of a dotted name whose declaration failed says so (leemath #52).
#[test]
fn all_errors_failed_dotted() {
    let tmp = scratch("allerrors2");
    std::fs::write(
        tmp.join("q.lee"),
        "def Q (n : Nat) : Prop := n = n\n\ntheorem Q.g (n : Nat) : Q n := by\n  exact Nat.le_refl n\n\nexample (n : Nat) : Q n := Q.g n\n",
    )
    .unwrap();
    let all = lee(&tmp, &["check", "--all-errors", "q.lee"]);
    let err = String::from_utf8_lossy(&all.stderr);
    assert!(err.contains("`Q.g` did not check"), "{err}");
}

/// `trace_state` prints the goals (leemath #53).
#[test]
fn trace_state() {
    let tmp = scratch("tracestate");
    std::fs::write(
        tmp.join("t.lee"),
        "theorem t (a b : Nat) (h : a = b) : b = a := by\n  trace_state\n  exact h.symm\n",
    )
    .unwrap();
    let out = lee(&tmp, &["check", "t.lee"]);
    assert_eq!(out.status.code(), Some(0));
    let so = String::from_utf8_lossy(&out.stdout);
    assert!(
        so.contains("t.lee:2:3: trace_state") && so.contains("⊢ b = a"),
        "{so}"
    );
}

/// `main` with the argument list, and `IO UInt32` as the exit status, under
/// `lee run` and in a built program; any other type of `main` is an error
/// (leemath: `main (args : List String)` used to do nothing, with status 0).
#[test]
fn main_args_and_status() {
    let tmp = scratch("mainargs");
    let write = |f: &str, s: &str| std::fs::write(tmp.join(f), s).unwrap();
    write(
        "a.lee",
        "def main (args : List String) : IO UInt32 := do\n  IO.println s!\"args: {args}\"\n  pure (UInt32.ofNat args.length)\n",
    );
    write(
        "u.lee",
        "def main : IO UInt32 := do\n  IO.println \"hi\"\n  pure 0\n",
    );
    write("bad.lee", "def main : Nat := 3\n");
    let so = |o: &Output| String::from_utf8_lossy(&o.stdout).into_owned();
    let out = lee(&tmp, &["run", "a.lee", "x", "y"]);
    assert_eq!(
        (out.status.code(), so(&out).as_str()),
        (Some(2), "args: [x, y]\n")
    );
    // `--` after the file is not passed on (leedb #6).
    let out = lee(&tmp, &["run", "a.lee", "--", "x", "y"]);
    assert_eq!(
        (out.status.code(), so(&out).as_str()),
        (Some(2), "args: [x, y]\n")
    );
    let out = lee(&tmp, &["run", "u.lee"]);
    assert_eq!((out.status.code(), so(&out).as_str()), (Some(0), "hi\n"));
    let out = lee(&tmp, &["run", "bad.lee"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("`main` has type `Nat`"));
    ok(&lee(&tmp, &["build", "-o", "a", "a.lee"]));
    let out = Command::new(tmp.join("a"))
        .args(["p", "q", "r"])
        .output()
        .unwrap();
    assert_eq!(
        (out.status.code(), so(&out).as_str()),
        (Some(3), "args: [p, q, r]\n")
    );
}

/// leedb #1, #2, #4: `Array UInt8` across `@[extern_c]` (VM and built
/// program), flags in `[ffi] run` reach the C compiler, and
/// `[ffi] optional = true` leaves out files that do not exist.
#[test]
fn ffi_bytes_flags_optional() {
    let tmp = scratch("ffibytes");
    let write = |f: &str, s: &str| {
        let p = tmp.join(f);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, s).unwrap();
    };
    write(
        "lee.toml",
        "[package]\nname = \"fb\"\nversion = \"0.1.0\"\nmain = \"src/Main.lee\"\n\n[ffi]\noptional = true\nbuild = [\"native/b.c\", \"-DVAL=42\", \"native/lib/missing.a\"]\nrun = [\"native/b.c\", \"-DVAL=42\", \"native/lib/missing.so\"]\n",
    );
    write(
        "native/b.c",
        "#include <stdint.h>\n#include <stdlib.h>\n\
         uint64_t val(void) { return VAL; }\n\
         uint64_t sum_bytes(const uint8_t *p, uint64_t n) { uint64_t s = 0; for (uint64_t i = 0; i < n; i++) s += p[i]; return s; }\n\
         uint8_t *rev_bytes(const uint8_t *p, uint64_t n, uint64_t *out) { uint8_t *r = malloc(n ? n : 1); for (uint64_t i = 0; i < n; i++) r[i] = p[n - 1 - i]; *out = n; return r; }\n",
    );
    write(
        "src/Main.lee",
        "@[extern_c \"val\"] opaque val : IO UInt64\n\
         @[extern_c \"sum_bytes\"] def sumBytes (b : Array UInt8) : UInt64 := 0\n\
         @[extern_c \"rev_bytes\"] opaque revBytes (b : Array UInt8) : IO (Array UInt8)\n\
         def main : IO Unit := do\n  IO.println (toString (← val))\n  IO.println (toString (sumBytes #[1, 2, 250]))\n  \
         let r ← revBytes #[1, 2, 3]\n  IO.println (toString (r.map (·.toNat)).toList)\n",
    );
    let want = "42\n253\n[3, 2, 1]\n";
    let out = lee(&tmp, &["run"]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        want,
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    ok(&lee(&tmp, &["build", "-o", "fb"]));
    let out = Command::new(tmp.join("fb")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), want);
}
