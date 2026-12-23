//! Cross-compiles some `tests/run` programs with `ruec build --target
//! riscv64`, runs them under Spike's proxy kernel (`spike pk`) and checks
//! their `-- expect:` lines. Skipped when `spike`,
//! `riscv64-unknown-elf-gcc` or `pk` is missing (`RUE_PK` names `pk`).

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
    if let Ok(p) = std::env::var("RUE_PK") {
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
    let tmp = std::env::temp_dir().join(format!("rue-cross-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let mut failed = Vec::new();
    for name in PROGRAMS {
        let src = root.join(format!("tests/run/{name}.rue"));
        let out = tmp.join(name);
        let built = Command::new(env!("CARGO_BIN_EXE_ruec"))
            .args(["build", "--target", "riscv64", "-o"])
            .arg(&out)
            .arg(&src)
            .env("RUE_PATH", root.join("lib"))
            .output()
            .expect("run ruec");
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
