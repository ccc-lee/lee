//! Boots every `tests/qemu/*.S` on QEMU `virt` (`-bios none`) and checks
//! the UART output against its `# expect:` lines. Skipped when
//! `qemu-system-riscv64` or `riscv64-unknown-elf-gcc` is not on PATH.

use std::io::Read;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

fn has(tool: &str) -> bool {
    Command::new("which")
        .arg(tool)
        .output()
        .is_ok_and(|o| o.status.success())
}

fn boot(elf: &Path) -> String {
    let mut child = Command::new("qemu-system-riscv64")
        .args([
            "-machine",
            "virt",
            "-bios",
            "none",
            "-nographic",
            "-no-reboot",
            "-kernel",
        ])
        .arg(elf)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start qemu");
    let start = Instant::now();
    while child.try_wait().expect("wait qemu").is_none() {
        if start.elapsed() > Duration::from_secs(30) {
            child.kill().ok();
            child.wait().ok();
            break;
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    let mut out = String::new();
    child.stdout.take().unwrap().read_to_string(&mut out).ok();
    out.replace('\r', "")
}

#[test]
fn qemu_boots() {
    if !has("qemu-system-riscv64") || !has("riscv64-unknown-elf-gcc") {
        eprintln!("qemu_boots: skipped (needs qemu-system-riscv64, riscv64-unknown-elf-gcc)");
        return;
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/qemu");
    let tmp = std::env::temp_dir().join(format!("rue-qemu-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let mut progs: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "S"))
        .collect();
    progs.sort();
    let mut failed = Vec::new();
    for src in &progs {
        let name = src.file_stem().unwrap().to_string_lossy().to_string();
        let elf = tmp.join(format!("{name}.elf"));
        let st = Command::new("riscv64-unknown-elf-gcc")
            .args([
                "-march=rv64ima_zicsr",
                "-mabi=lp64",
                "-nostdlib",
                "-nostartfiles",
            ])
            .args(["-mcmodel=medany", "-Wl,--no-warn-rwx-segments", "-T"])
            .arg(dir.join("link.ld"))
            .arg("-o")
            .arg(&elf)
            .arg(src)
            .status()
            .expect("run gcc");
        assert!(st.success(), "{name}: assembling failed");
        let want: Vec<String> = std::fs::read_to_string(src)
            .unwrap()
            .lines()
            .filter_map(|l| l.strip_prefix("# expect: ").map(str::to_string))
            .collect();
        let got = boot(&elf);
        let got: Vec<&str> = got.lines().collect();
        if got != want {
            failed.push(format!("{name}: expected {want:?}, got {got:?}"));
        }
    }
    std::fs::remove_dir_all(&tmp).ok();
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}
