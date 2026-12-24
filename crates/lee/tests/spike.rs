//! Compares the RV64 model (`lib/Models/Rv64.lee`) with Spike: every
//! `tests/spike/*.S` program runs on both, and the registers it writes
//! must agree. Skipped when `spike` or `riscv64-unknown-elf-gcc` is not
//! on PATH.

use std::path::Path;
use std::process::Command;

fn has(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok()
        || Command::new("which")
            .arg(tool)
            .output()
            .is_ok_and(|o| o.status.success())
}

#[test]
fn spike_agrees() {
    if !has("spike") || !has("riscv64-unknown-elf-gcc") || !has("python3") {
        eprintln!("spike_agrees: skipped (needs spike, riscv64-unknown-elf-gcc, python3)");
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = root.join("tests/spike");
    let mut progs: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "S"))
        .collect();
    progs.sort();
    let out = Command::new("python3")
        .arg(dir.join("compare.py"))
        .args(&progs)
        .env("LEE_BIN", env!("CARGO_BIN_EXE_lee"))
        .output()
        .expect("run compare.py");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    eprint!("{text}");
    assert!(
        out.status.success(),
        "the model and Spike disagree:\n{text}"
    );
}
