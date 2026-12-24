//! Kernel tests over `tests/core/`.
//!
//! - `tests/core/accept/*.core`: `lee-check` must pass.
//! - `tests/core/reject/*.core`: `lee-check` must exit 1, and stderr must
//!   contain the text of every `-- error: TEXT` line.

use std::path::{Path, PathBuf};
use std::process::Command;

fn files(kind: &str) -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/core")
        .join(kind);
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir)
        .map(|rd| {
            rd.flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|e| e == "core"))
                .collect()
        })
        .unwrap_or_default();
    v.sort();
    v
}

#[test]
fn core_files() {
    let mut failures = Vec::new();
    let mut count = 0;
    for f in files("accept") {
        count += 1;
        let o = Command::new(env!("CARGO_BIN_EXE_lee-check"))
            .arg(&f)
            .output()
            .unwrap();
        if !o.status.success() {
            failures.push(format!(
                "{}: expected pass\n{}",
                f.display(),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
    }
    for f in files("reject") {
        count += 1;
        let src = std::fs::read_to_string(&f).unwrap();
        let o = Command::new(env!("CARGO_BIN_EXE_lee-check"))
            .arg(&f)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&o.stderr);
        if o.status.code() != Some(1) {
            failures.push(format!(
                "{}: expected exit 1, got {:?}\n{err}",
                f.display(),
                o.status.code()
            ));
            continue;
        }
        for l in src.lines() {
            if let Some(want) = l.trim_start().strip_prefix("-- error:") {
                let want = want.trim();
                if !err.contains(want) {
                    failures.push(format!("{}: stderr lacks `{want}`\n{err}", f.display()));
                }
            }
        }
    }
    if !failures.is_empty() {
        panic!(
            "{} of {count} core tests failed:\n\n{}",
            failures.len(),
            failures.join("\n\n")
        );
    }
}
