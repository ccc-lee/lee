//! Golden tests over `tests/`.
//!
//! - `tests/accept/**/*.lee`: `lee check` must succeed.
//! - `tests/reject/**/*.lee`: `lee check` must exit 1, and stderr must contain
//!   the text of every `-- error: TEXT` line.
//! - `tests/run/**/*.lee`: `lee run` must succeed, and stdout must equal the
//!   `-- expect: TEXT` lines, one per output line. When the file has a
//!   `main`, `lee dump --ir` must succeed and print balanced s-expressions,
//!   and the executable from `lee build` must print what `lee run --no-eval`
//!   prints (skipped when there is no `cc`). `Sem.lee` must print the same
//!   too, unless a `-- sem: REASON` line says why not (it is a slow
//!   interpreter). With a `-- rv: …` line, the program's `result` compiled
//!   to RISC-V (`compiler/back/RvRun.lee`) must print the same too.
//!
//! - `tests/hw/**/*.lee`: `lee run` prints SystemVerilog (a module and a
//!   testbench), a line `// ---`, then Lee's simulation, one line per cycle;
//!   Icarus Verilog's run of the testbench must print the same lines
//!   (skipped when there is no `iverilog`), and Yosys must synthesize the
//!   module and pass `check -assert` (skipped when there is no `yosys`, and
//!   for a module of more than 1 MB of Verilog).
//!
//! Set `LEE_TEST_FILTER=substr` to run a subset.

use std::path::{Path, PathBuf};
use std::process::Command;

/// `hw` runs yosys, which can take a lot of memory: it runs alone (a write
/// lock), the other tests side by side (read locks), so the suite fits in a
/// few GB.
static HEAVY: std::sync::RwLock<()> = std::sync::RwLock::new(());

fn alone() -> std::sync::RwLockWriteGuard<'static, ()> {
    HEAVY.write().unwrap_or_else(|e| e.into_inner())
}

fn shared() -> std::sync::RwLockReadGuard<'static, ()> {
    HEAVY.read().unwrap_or_else(|e| e.into_inner())
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests")
}

fn collect(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect(&p, ext, out);
        } else if p.extension().is_some_and(|e| e == ext) {
            out.push(p);
        }
    }
}

fn directives(src: &str, key: &str) -> Vec<String> {
    let tag = format!("-- {key}:");
    src.lines()
        .filter_map(|l| l.trim_start().strip_prefix(&tag))
        .map(|s| s.strip_prefix(' ').unwrap_or(s).to_string())
        .collect()
}

fn files(kind: &str) -> Vec<PathBuf> {
    let mut v = Vec::new();
    collect(&root().join(kind), "lee", &mut v);
    if let Ok(f) = std::env::var("LEE_TEST_FILTER") {
        v.retain(|p| p.to_string_lossy().contains(&f));
    }
    v
}

/// Runs `job` on every file on all cores (or `LEE_TEST_JOBS` at a time,
/// which `scripts/test-guarded.sh` sets to keep memory down); the
/// failures, in file order.
fn par(files: &[PathBuf], job: impl Fn(&Path) -> Vec<String> + Sync) -> Vec<String> {
    let n = std::env::var("LEE_TEST_JOBS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(4, |n| n.get()));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results = std::sync::Mutex::new(vec![Vec::new(); files.len()]);
    std::thread::scope(|sc| {
        for _ in 0..n.min(files.len().max(1)) {
            sc.spawn(|| loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                let Some(f) = files.get(i) else { break };
                let r = job(f);
                results.lock().unwrap()[i] = r;
            });
        }
    });
    results.into_inner().unwrap().concat()
}

fn lee(args: &[&str], file: &Path) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_lee"))
        .args(args)
        .arg(file)
        .current_dir(root().join(".."))
        .output()
        .expect("spawn lee")
}

fn has_cc() -> bool {
    Command::new("cc").arg("--version").output().is_ok()
}

/// Builds `f` with the Lee backend and compares the executable's output
/// with the VM's (`main` only: `#eval` runs at compile time).
fn native(f: &Path) -> Option<String> {
    let dir = std::env::temp_dir().join(format!("lee-golden-{}", std::process::id()));
    std::fs::create_dir_all(&dir).ok()?;
    let exe = dir.join(f.file_stem()?);
    let b = Command::new(env!("CARGO_BIN_EXE_lee"))
        .args(["build", "-o"])
        .arg(&exe)
        .arg(f)
        .output()
        .ok()?;
    if !b.status.success() {
        return Some(format!(
            "{}: lee build failed\n{}",
            f.display(),
            String::from_utf8_lossy(&b.stderr)
        ));
    }
    let vm = lee(&["run", "--no-eval"], f);
    let run = Command::new(&exe)
        .current_dir(root().join(".."))
        .output()
        .ok()?;
    let (want, got) = (
        String::from_utf8_lossy(&vm.stdout),
        String::from_utf8_lossy(&run.stdout),
    );
    if !run.status.success() || want != got {
        return Some(format!(
            "{}: native output differs (status {:?})\n--- vm\n{want}--- native\n{got}--- stderr\n{}",
            f.display(),
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        ));
    }
    None
}

/// Every line is one balanced s-expression; strings may hold parentheses.
fn balanced(text: &str) -> bool {
    text.lines().all(|line| {
        let (mut depth, mut in_str, mut esc) = (0i64, false, false);
        for c in line.chars() {
            match (in_str, esc, c) {
                (true, true, _) => esc = false,
                (true, false, '\\') => esc = true,
                (true, false, '"') => in_str = false,
                (true, false, _) => {}
                (false, _, '"') => in_str = true,
                (false, _, '(') => depth += 1,
                (false, _, ')') => {
                    depth -= 1;
                    if depth < 0 {
                        return false;
                    }
                }
                _ => {}
            }
        }
        depth == 0 && !in_str
    }) && !text.is_empty()
}

/// A tool named by a `-- needs: TOOL` line that cannot be run: the test is
/// skipped.
fn missing_tool(f: &Path) -> bool {
    let src = std::fs::read_to_string(f).unwrap();
    directives(&src, "needs").iter().any(|t| {
        let missing = Command::new(t.trim()).arg("--version").output().is_err();
        if missing {
            eprintln!("{}: no `{}`, skipped", f.display(), t.trim());
        }
        missing
    })
}

#[test]
fn golden() {
    let _lock = shared();
    let mut failures = Vec::new();
    let accept = files("accept");
    let mut count = accept.len();
    failures.extend(par(&accept, |f| {
        if missing_tool(f) {
            return vec![];
        }
        let o = lee(&["check"], f);
        if o.status.success() {
            return vec![];
        }
        vec![format!(
            "{}: expected accept, got {:?}\n{}",
            f.display(),
            o.status.code(),
            String::from_utf8_lossy(&o.stderr)
        )]
    }));
    let reject = files("reject");
    count += reject.len();
    failures.extend(par(&reject, |f| {
        let mut failures = Vec::new();
        if missing_tool(f) {
            return failures;
        }
        let src = std::fs::read_to_string(f).unwrap();
        let o = lee(&["check"], f);
        let err = String::from_utf8_lossy(&o.stderr);
        if o.status.code() != Some(1) {
            failures.push(format!(
                "{}: expected exit 1, got {:?}\n{err}",
                f.display(),
                o.status.code()
            ));
            return failures;
        }
        for want in directives(&src, "error") {
            if !err.contains(&want) {
                failures.push(format!("{}: stderr lacks `{want}`:\n{err}", f.display()));
            }
        }
        failures
    }));
    let run = files("run");
    count += run.len();
    failures.extend(par(&run, |f| {
        let mut failures = Vec::new();
        let src = std::fs::read_to_string(f).unwrap();
        let o = lee(&["run"], f);
        let out = String::from_utf8_lossy(&o.stdout);
        let want: String = directives(&src, "expect")
            .iter()
            .map(|l| format!("{l}\n"))
            .collect();
        if src.contains("def main") {
            let ir = lee(&["dump", "--ir"], f);
            let text = String::from_utf8_lossy(&ir.stdout);
            if !ir.status.success() || !balanced(&text) {
                failures.push(format!(
                    "{}: dump --ir: status {:?}, balanced {}\n{}",
                    f.display(),
                    ir.status.code(),
                    balanced(&text),
                    String::from_utf8_lossy(&ir.stderr)
                ));
            }
        }
        if src.contains("def main") && has_cc() {
            if let Some(e) = native(f) {
                failures.push(e);
            }
        }
        if !o.status.success() || out != want {
            failures.push(format!(
                "{}: status {:?}\n--- want\n{want}--- got\n{out}--- stderr\n{}",
                f.display(),
                o.status.code(),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
        failures
    }));
    if !failures.is_empty() {
        panic!(
            "{} of {count} golden tests failed:\n\n{}",
            failures.len(),
            failures.join("\n\n")
        );
    }
    eprintln!("{count} golden tests passed");
}

/// The evaluator of the erased program written in Lee
/// (`compiler/back/Sem.lee`, built natively) prints what the VM prints for
/// every `tests/run` program with a `main`.
/// The mathematics in `examples/math` (ported from Lean) checks.
#[test]
fn math_examples() {
    let _lock = shared();
    let mut v = Vec::new();
    collect(&root().join("../examples/math"), "lee", &mut v);
    assert!(!v.is_empty(), "no files in examples/math");
    let failures = par(&v, |f| {
        let o = lee(&["check"], f);
        if o.status.success() {
            return vec![];
        }
        vec![format!(
            "{}: {}",
            f.display(),
            String::from_utf8_lossy(&o.stderr)
        )]
    });
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn ir_semantics() {
    let _lock = shared();
    if !has_cc() {
        eprintln!("no cc: skipped");
        return;
    }
    let dir = std::env::temp_dir().join(format!("lee-sem-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join("sem");
    let b = Command::new(env!("CARGO_BIN_EXE_lee"))
        .args(["build", "-o"])
        .arg(&exe)
        .arg(root().join("../compiler/back/Sem.lee"))
        .output()
        .expect("spawn lee");
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let run: Vec<PathBuf> = files("run")
        .into_iter()
        .filter(|f| {
            let src = std::fs::read_to_string(f).unwrap();
            src.contains("def main") && directives(&src, "sem").is_empty()
        })
        .collect();
    let count = run.len();
    let failures = par(&run, |f| {
        let ir = lee(&["dump", "--ir"], f);
        let stem = f.file_stem().unwrap().to_string_lossy().to_string();
        let path = dir.join(format!("{stem}.ir"));
        std::fs::write(&path, &ir.stdout).unwrap();
        let vm = lee(&["run", "--no-eval"], f);
        let sem = Command::new(&exe).arg(&path).output().expect("spawn sem");
        if sem.stdout == vm.stdout {
            return vec![];
        }
        vec![format!(
            "{}:\n--- VM\n{}--- Sem.lee\n{}",
            f.display(),
            String::from_utf8_lossy(&vm.stdout),
            String::from_utf8_lossy(&sem.stdout)
        )]
    });
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        failures.is_empty(),
        "{} of {count} programs differ:\n\n{}",
        failures.len(),
        failures.join("\n\n")
    );
    eprintln!("{count} programs agree");
}

/// The RISC-V backend: for every `tests/run` program with a `-- rv:` line,
/// `compiler/back/RvRun.lee` (built natively) runs the program's `result`
/// compiled to RV32I on `Models.RiscV` and prints what the VM prints.
#[test]
fn rv_backend() {
    let _lock = shared();
    if !has_cc() {
        eprintln!("no cc: skipped");
        return;
    }
    let dir = std::env::temp_dir().join(format!("lee-rv-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join("rvrun");
    let b = Command::new(env!("CARGO_BIN_EXE_lee"))
        .args(["build", "-o"])
        .arg(&exe)
        .arg(root().join("../compiler/back/RvRun.lee"))
        .output()
        .expect("spawn lee");
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let run: Vec<PathBuf> = files("run")
        .into_iter()
        .filter(|f| !directives(&std::fs::read_to_string(f).unwrap(), "rv").is_empty())
        .collect();
    let count = run.len();
    let failures = par(&run, |f| {
        let ir = lee(&["dump", "--ir"], f);
        let stem = f.file_stem().unwrap().to_string_lossy().to_string();
        let path = dir.join(format!("{stem}.ir"));
        std::fs::write(&path, &ir.stdout).unwrap();
        let vm = lee(&["run", "--no-eval"], f);
        let rv = Command::new(&exe).arg(&path).output().expect("spawn rvrun");
        if rv.stdout == vm.stdout {
            return vec![];
        }
        vec![format!(
            "{}:\n--- VM\n{}--- RISC-V\n{}",
            f.display(),
            String::from_utf8_lossy(&vm.stdout),
            String::from_utf8_lossy(&rv.stdout)
        )]
    });
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        failures.is_empty(),
        "{} of {count} programs differ:\n\n{}",
        failures.len(),
        failures.join("\n\n")
    );
    eprintln!("{count} programs agree on RISC-V");
}

/// S1: the backend built by the VM-hosted backend compiles its own program
/// to the same C.
#[test]
fn backend_fixed_point() {
    let _lock = shared();
    if !has_cc() {
        eprintln!("no cc: skipped");
        return;
    }
    let dir = std::env::temp_dir().join(format!("lee-s1-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join("lee-back");
    let back = root().join("../compiler/back/Back.lee");
    let b = Command::new(env!("CARGO_BIN_EXE_lee"))
        .env("LEE_VM_BACKEND", "1")
        .args(["build", "-o"])
        .arg(&exe)
        .arg(&back)
        .output()
        .expect("spawn lee");
    assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
    let again = dir.join("again.c");
    let s = Command::new(&exe)
        .arg(dir.join("lee-back.ir"))
        .arg(&again)
        .status()
        .expect("spawn lee-back");
    assert!(s.success());
    let c1 = std::fs::read(dir.join("lee-back.c")).unwrap();
    let c2 = std::fs::read(&again).unwrap();
    assert!(c1 == c2, "the native backend writes different C");
    let _ = std::fs::remove_dir_all(&dir);
}

fn has_yosys() -> bool {
    Command::new("yosys")
        .arg("-V")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// Synthesizes the circuit (the text before the testbench) with Yosys.
/// `check -assert` runs before optimization, which would hide an undriven
/// wire; it fails on undriven wires, multiple drivers and loops.
fn synthesize(tmp: &Path, stem: &str, sv: &str) -> Result<(), String> {
    let module = sv.split("module tb;").next().unwrap_or(sv);
    let top = module
        .strip_prefix("module ")
        .and_then(|r| r.split('(').next())
        .ok_or("the Verilog does not start with a module")?;
    let src = tmp.join(format!("{stem}_synth.sv"));
    std::fs::write(&src, module).unwrap();
    // A very large module (the CPU's Verilog is about 14 MB: the netlist
    // printer does not share subexpressions yet) takes yosys about 3 GB,
    // more than the test suite's memory cap; Icarus still runs it.
    if module.len() > 1 << 20 {
        eprintln!("{stem}: {} bytes of Verilog, yosys skipped", module.len());
        return Ok(());
    }
    let script = format!(
        "read_verilog -sv {}; hierarchy -top {top}; proc; check -assert; synth -top {top}",
        src.display()
    );
    let o = Command::new("yosys")
        .args(["-q", "-p", &script])
        .output()
        .map_err(|e| e.to_string())?;
    if o.status.success() {
        Ok(())
    } else {
        Err(format!(
            "yosys failed\n{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        ))
    }
}

fn has_iverilog() -> bool {
    Command::new("iverilog").arg("-V").output().is_ok()
}

/// Circuits: the simulator's run of the printed Verilog equals Lee's.
#[test]
fn hw() {
    let _lock = alone();
    let mut failures = Vec::new();
    let tmp = std::env::temp_dir().join(format!("lee-hw-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let hw = files("hw");
    failures.extend(par(&hw, |f| {
        let mut failures = Vec::new();
        let out = lee(&["run", "--no-eval"], f);
        let stdout = String::from_utf8_lossy(&out.stdout).to_string();
        if !out.status.success() {
            failures.push(format!(
                "{}: lee run failed\n{}",
                f.display(),
                String::from_utf8_lossy(&out.stderr)
            ));
            return failures;
        }
        let Some((sv, expect)) = stdout.split_once("// ---\n") else {
            failures.push(format!("{}: no `// ---` line", f.display()));
            return failures;
        };
        let stem = f.file_stem().unwrap().to_string_lossy().to_string();
        if has_yosys() {
            if let Err(e) = synthesize(&tmp, &stem, sv) {
                failures.push(format!("{}: {e}", f.display()));
            }
        } else {
            eprintln!("no yosys: synthesis of {} skipped", f.display());
        }
        if !has_iverilog() {
            eprintln!("no iverilog: {} skipped", f.display());
            return failures;
        }
        let (src, exe) = (
            tmp.join(format!("{stem}.sv")),
            tmp.join(format!("{stem}.vvp")),
        );
        std::fs::write(&src, sv).unwrap();
        let c = Command::new("iverilog")
            .args(["-g2012", "-o"])
            .arg(&exe)
            .arg(&src)
            .output()
            .unwrap();
        if !c.status.success() {
            failures.push(format!(
                "{}: iverilog failed\n{}",
                f.display(),
                String::from_utf8_lossy(&c.stderr)
            ));
            return failures;
        }
        let r = Command::new("vvp").arg("-n").arg(&exe).output().unwrap();
        let got: Vec<String> = String::from_utf8_lossy(&r.stdout)
            .lines()
            .filter(|l| !l.contains("$finish"))
            .map(|l| l.to_string())
            .collect();
        let want: Vec<String> = expect.lines().map(|l| l.to_string()).collect();
        if got != want {
            failures.push(format!(
                "{}: the simulator disagrees with Lee\nlee:\n{}\niverilog:\n{}",
                f.display(),
                want.join("\n"),
                got.join("\n")
            ));
        }
        failures
    }));
    let _ = std::fs::remove_dir_all(&tmp);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

fn has_lean() -> bool {
    Command::new("lean")
        .arg("--print-libdir")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// `tests/lean/*.lee` import Lean's declarations (`import Lean.…`): they
/// must check, or, with a first line `-- error: …`, fail with that message.
/// Skipped without a Lean toolchain.
#[test]
fn lean() {
    let _lock = shared();
    if !has_lean() {
        eprintln!("no Lean toolchain: tests/lean skipped");
        return;
    }
    let mut failures = Vec::new();
    for f in files("lean") {
        let src = std::fs::read_to_string(&f).unwrap();
        let wants = directives(&src, "error");
        let o = lee(&["check"], &f);
        let err = String::from_utf8_lossy(&o.stderr);
        let want_code = if wants.is_empty() { 0 } else { 1 };
        if o.status.code() != Some(want_code) {
            failures.push(format!(
                "{}: expected exit {want_code}, got {:?}\n{err}",
                f.display(),
                o.status.code()
            ));
            continue;
        }
        for want in wants {
            if !err.contains(&want) {
                failures.push(format!("{}: stderr lacks `{want}`:\n{err}", f.display()));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// `tests/ffi/X.lee` with its C code `X.c` (`lee --ffi X.c`): run on the
/// VM (unless the file says `-- native-only`) and built natively, each
/// printing the `-- expect:` lines. Skipped without a C compiler.
#[test]
fn ffi() {
    let _lock = shared();
    if !has_cc() {
        eprintln!("no C compiler: tests/ffi skipped");
        return;
    }
    let mut failures = Vec::new();
    let tmp = std::env::temp_dir().join(format!("lee-ffi-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    for f in files("ffi") {
        let src = std::fs::read_to_string(&f).unwrap();
        let want: String = directives(&src, "expect")
            .iter()
            .map(|l| format!("{l}\n"))
            .collect();
        let c = f.with_extension("c");
        let c = c.to_string_lossy().to_string();
        if !src.lines().any(|l| l.trim() == "-- native-only") {
            let o = lee(&["run", "--ffi", &c], &f);
            let got = String::from_utf8_lossy(&o.stdout);
            if !o.status.success() || got != want {
                failures.push(format!(
                    "{} (VM): got\n{got}{}",
                    f.display(),
                    String::from_utf8_lossy(&o.stderr)
                ));
            }
        }
        let exe = tmp.join(f.file_stem().unwrap());
        let exe_s = exe.to_string_lossy().to_string();
        let o = lee(&["build", "--ffi", &c, "-o", &exe_s], &f);
        if !o.status.success() {
            failures.push(format!(
                "{} (build): {}",
                f.display(),
                String::from_utf8_lossy(&o.stderr)
            ));
            continue;
        }
        let o = Command::new(&exe).output().unwrap();
        let got = String::from_utf8_lossy(&o.stdout);
        if got != want {
            failures.push(format!("{} (native): got\n{got}", f.display()));
        }
    }
    let _ = std::fs::remove_dir_all(&tmp);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// `lee report` lists what a file takes on trust.
#[test]
fn trust_report() {
    let _lock = shared();
    let r = lee(
        &["report", "--json"],
        &root().join("run/unsafe_trusted.lee"),
    );
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    let out = String::from_utf8_lossy(&r.stdout);
    assert!(out.contains("\"trusted\":[\"roundTrip\"]"), "{out}");
    assert!(out.contains("\"Raw.load64\""), "{out}");
    assert!(out.contains("\"axioms\":[]"), "{out}");
}

/// Every ```lee block of `doc/syntax.md` is a whole file that checks: the
/// specification's examples cannot drift from the parser. The same holds
/// for the tutorials.
#[test]
fn syntax_doc() {
    let _lock = shared();
    for name in ["syntax.md", "tutorial.md", "proofs.md"] {
        doc_blocks(name);
    }
}

fn doc_blocks(name: &str) {
    let doc = root().join("../doc").join(name);
    let Ok(text) = std::fs::read_to_string(&doc) else {
        return;
    };
    let stem = name.trim_end_matches(".md");
    let tmp = std::env::temp_dir().join(format!("lee-{stem}-doc-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let mut blocks = Vec::new();
    let mut cur: Option<(usize, String)> = None;
    for (i, line) in text.lines().enumerate() {
        match &mut cur {
            None if line.trim_start() == "```lee" => cur = Some((i + 1, String::new())),
            Some((start, body)) if line.trim_start() == "```" => {
                blocks.push((*start, std::mem::take(body)));
                cur = None;
            }
            Some((_, body)) => {
                body.push_str(line);
                body.push('\n');
            }
            None => {}
        }
    }
    assert!(cur.is_none(), "doc/{name}: an unclosed ```lee block");
    let files: Vec<PathBuf> = blocks
        .iter()
        .map(|(line, body)| {
            let f = tmp.join(format!("line{line}.lee"));
            std::fs::write(&f, body).unwrap();
            f
        })
        .collect();
    let failures = par(&files, |f| {
        let out = lee(&["check"], f);
        if out.status.success() {
            return vec![];
        }
        let line = f.file_stem().unwrap().to_string_lossy().replace("line", "");
        vec![format!(
            "doc/{name}:{line}: the example does not check:\n{}",
            String::from_utf8_lossy(&out.stderr)
        )]
    });
    let _ = std::fs::remove_dir_all(&tmp);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// `tests/compat`: programs written against the v1.0 syntax. From v1.0 on
/// they are never edited; every v1.x must still check them all.
#[test]
fn compat() {
    let _lock = shared();
    let failures = par(&files("compat"), |f| {
        let out = lee(&["check"], f);
        if out.status.success() {
            vec![]
        } else {
            vec![format!(
                "{}: no longer checks:\n{}",
                f.display(),
                String::from_utf8_lossy(&out.stderr)
            )]
        }
    });
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// `trace_state` prints the goals on every check, also when the theorem's
/// proof could come from the proof cache.
#[test]
fn trace_state_with_cache() {
    let _lock = shared();
    let tmp = std::env::temp_dir().join(format!("lee-trace-cache-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let f = tmp.join("t.lee");
    std::fs::write(
        &f,
        "theorem t (a b : Nat) (h : a = b) : b = a := by\n  trace_state\n  exact h.symm\n",
    )
    .unwrap();
    for run in 1..=2 {
        let out = Command::new(env!("CARGO_BIN_EXE_lee"))
            .arg("check")
            .arg(&f)
            .env("LEE_CACHE_DIR", tmp.join("cache"))
            .output()
            .expect("spawn lee");
        let all = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(out.status.success(), "run {run}: {all}");
        assert!(
            all.contains("⊢ b = a"),
            "run {run}: no goal printed:\n{all}"
        );
    }
    let _ = std::fs::remove_dir_all(&tmp);
}

/// `lee run -O FILE ARGS`: built natively into the cache and run; the
/// arguments reach `main`, and its exit code is `lee`'s.
#[test]
fn run_native() {
    let _lock = shared();
    if !has_cc() {
        eprintln!("no C compiler: run -O skipped");
        return;
    }
    let f = root().join("run_native/args.lee");
    let o = Command::new(env!("CARGO_BIN_EXE_lee"))
        .args(["run", "-O"])
        .arg(&f)
        .args(["a", "b c"])
        .current_dir(root().join(".."))
        .output()
        .expect("spawn lee");
    assert_eq!(String::from_utf8_lossy(&o.stdout), "[a, b c]\n");
    assert_eq!(
        o.status.code(),
        Some(3),
        "{}",
        String::from_utf8_lossy(&o.stderr)
    );
}
