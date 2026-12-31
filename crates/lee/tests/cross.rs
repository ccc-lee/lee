//! Cross-compiles some `tests/run` programs with `lee build --target
//! riscv64`, runs them under Spike's proxy kernel (`spike pk`) and checks
//! their `-- expect:` lines; then builds them with `--target riscv64-virt`
//! and boots them bare metal on QEMU `virt`. Skipped when the tools are
//! missing (`LEE_PK` names `pk`).

use std::path::{Path, PathBuf};
use std::process::Command;

const PROGRAMS: &[&str] = &["big_patterns", "requires", "rv64", "smode", "rv64_atomic"];

fn has(tool: &str) -> bool {
    Command::new("which")
        .arg(tool)
        .output()
        .is_ok_and(|o| o.status.success())
}

fn pk() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("LEE_PK") {
        return Some(p.into());
    }
    let out = Command::new("which").arg("pk").output().ok()?;
    if out.status.success() {
        return Some(String::from_utf8_lossy(&out.stdout).trim().into());
    }
    let brew = Path::new("/opt/homebrew/Cellar/riscv-pk/main/riscv64-unknown-elf/bin/pk");
    brew.exists().then(|| brew.to_path_buf())
}

#[test]
fn riscv64_programs_run() {
    let Some(pk) = pk() else {
        eprintln!("riscv64_programs_run: skipped (no pk)");
        return;
    };
    if !has("spike") || !has("riscv64-unknown-elf-gcc") {
        eprintln!("riscv64_programs_run: skipped (needs spike, riscv64-unknown-elf-gcc)");
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let tmp = std::env::temp_dir().join(format!("lee-cross-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let mut failed = Vec::new();
    for name in PROGRAMS {
        let src = root.join(format!("tests/run/{name}.lee"));
        let out = tmp.join(name);
        let built = Command::new(env!("CARGO_BIN_EXE_lee"))
            .args(["build", "--target", "riscv64", "-o"])
            .arg(&out)
            .arg(&src)
            .env("LEE_PATH", root.join("lib"))
            .output()
            .expect("run lee");
        if !built.status.success() {
            failed.push(format!(
                "{name}: build failed: {}",
                String::from_utf8_lossy(&built.stderr)
            ));
            continue;
        }
        let run = Command::new("spike")
            .arg(&pk)
            .arg(&out)
            .output()
            .expect("run spike");
        let got: Vec<String> = String::from_utf8_lossy(&run.stdout)
            .lines()
            .filter(|l| *l != "bbl loader")
            .map(str::to_string)
            .collect();
        let want: Vec<String> = std::fs::read_to_string(&src)
            .unwrap()
            .lines()
            .filter_map(|l| l.strip_prefix("-- expect: ").map(str::to_string))
            .collect();
        if got != want {
            failed.push(format!("{name}: expected {want:?}, got {got:?}"));
        }
    }
    std::fs::remove_dir_all(&tmp).ok();
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

/// Boots `elf` on QEMU `virt`, killing it after 60 s: whether it exited
/// with status 0, and its output lines.
fn boot(elf: &Path) -> (bool, Vec<String>) {
    use std::io::Read;
    let mut child = Command::new("qemu-system-riscv64")
        .args([
            "-machine",
            "virt",
            "-bios",
            "none",
            "-m",
            "512M",
            "-nographic",
            "-no-reboot",
        ])
        .arg("-kernel")
        .arg(elf)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .expect("start qemu");
    let start = std::time::Instant::now();
    let ok = loop {
        if let Some(st) = child.try_wait().expect("wait qemu") {
            break st.success();
        }
        if start.elapsed() > std::time::Duration::from_secs(60) {
            child.kill().ok();
            child.wait().ok();
            break false;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    };
    let mut out = String::new();
    child.stdout.take().unwrap().read_to_string(&mut out).ok();
    (
        ok,
        out.replace('\r', "").lines().map(str::to_string).collect(),
    )
}

fn expected(src: &Path) -> Vec<String> {
    std::fs::read_to_string(src)
        .unwrap()
        .lines()
        .filter_map(|l| l.strip_prefix("-- expect: ").map(str::to_string))
        .collect()
}

#[test]
fn riscv64_programs_boot_on_qemu() {
    if !has("qemu-system-riscv64") || !has("riscv64-unknown-elf-gcc") {
        eprintln!("riscv64_programs_boot_on_qemu: skipped (needs qemu-system-riscv64, riscv64-unknown-elf-gcc)");
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let tmp = std::env::temp_dir().join(format!("lee-virt-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let mut failed = Vec::new();
    // Some `tests/run` programs, and every `tests/virt` program (bare
    // metal only: they drive the machine's devices).
    let mut srcs: Vec<PathBuf> = PROGRAMS
        .iter()
        .map(|n| root.join(format!("tests/run/{n}.lee")))
        .collect();
    let mut virt: Vec<PathBuf> = std::fs::read_dir(root.join("tests/virt"))
        .map(|d| d.filter_map(|e| e.ok().map(|e| e.path())).collect())
        .unwrap_or_default();
    virt.retain(|p| p.extension().is_some_and(|e| e == "lee"));
    virt.sort();
    srcs.extend(virt);
    for src in &srcs {
        let name = src.file_stem().unwrap().to_string_lossy().into_owned();
        let out = tmp.join(&name);
        // A `tests/virt/NAME.c` beside the program is its operating
        // system's side (system calls), built with `-DLEE_STDIO_FILES`.
        let c = src.with_extension("c");
        let mut ffi: Vec<std::ffi::OsString> = Vec::new();
        if c.exists() {
            ffi.extend(["--ffi".into(), c.into_os_string()]);
            ffi.extend(["--ffi".into(), "-DLEE_STDIO_FILES".into()]);
        }
        let built = Command::new(env!("CARGO_BIN_EXE_lee"))
            .args(["build", "--target", "riscv64-virt"])
            .args(&ffi)
            .arg("-o")
            .arg(&out)
            .arg(src)
            .env("LEE_PATH", root.join("lib"))
            .output()
            .expect("run lee");
        if !built.status.success() {
            failed.push(format!(
                "{name}: build failed: {}",
                String::from_utf8_lossy(&built.stderr)
            ));
            continue;
        }
        let (ok, got) = boot(&out);
        let want = expected(src);
        if got != want || !ok {
            failed.push(format!(
                "{name}: expected {want:?}, got {got:?} (exited cleanly: {ok})"
            ));
        }
    }
    std::fs::remove_dir_all(&tmp).ok();
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}
