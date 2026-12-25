//! `lee test`: checks and runs test files, in parallel, against the
//! comments in them (the same ones as the repository's golden tests):
//!
//! - `-- expect: TEXT`: `lee run` must succeed and print exactly these
//!   lines (without any, it only has to succeed);
//! - `-- error: TEXT`: `lee check` must fail, and its output must contain
//!   every such text.
//!
//! In a project the test files are `tests/**/*.lee`; otherwise the files
//! and directories given. Every test runs in its own `lee` process.

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const USAGE: &str = "usage: lee test [-j N] [--ffi LIB]... [FILTER] [FILE|DIR...]";

fn collect(p: &Path, out: &mut Vec<PathBuf>) {
    if p.is_dir() {
        let mut es: Vec<PathBuf> = match std::fs::read_dir(p) {
            Ok(r) => r.filter_map(|e| e.ok().map(|e| e.path())).collect(),
            Err(_) => return,
        };
        es.sort();
        for e in es {
            collect(&e, out);
        }
    } else if p.extension().is_some_and(|x| x == "lee") {
        out.push(p.to_path_buf());
    }
}

fn directives(src: &str, key: &str) -> Vec<String> {
    let tag = format!("-- {key}:");
    src.lines()
        .filter_map(|l| l.trim_start().strip_prefix(&tag))
        .map(|t| t.strip_prefix(' ').unwrap_or(t).to_string())
        .collect()
}

/// A path as short as it can be: from the current directory.
fn show(p: &Path) -> String {
    let cwd = std::env::current_dir().ok();
    let rel = cwd.as_deref().and_then(|c| {
        p.strip_prefix(c)
            .ok()
            .or_else(|| p.strip_prefix(c.canonicalize().ok()?).ok())
    });
    rel.unwrap_or(p).display().to_string()
}

/// `None` when the test passes; else what went wrong.
fn run_one(exe: &Path, f: &Path, ffi: &[String]) -> Option<String> {
    let src = match std::fs::read_to_string(f) {
        Ok(s) => s,
        Err(e) => return Some(format!("cannot read: {e}")),
    };
    let errors = directives(&src, "error");
    // `--ffi` goes to `lee run` (as `[ffi]` in `lee.toml` does by itself).
    let lee = |cmd: &str| {
        let mut c = Command::new(exe);
        c.arg(cmd);
        if cmd == "run" {
            for l in ffi {
                c.arg("--ffi").arg(l);
            }
        }
        c.arg(f).output()
    };
    if !errors.is_empty() {
        let o = match lee("check") {
            Ok(o) => o,
            Err(e) => return Some(format!("cannot run lee: {e}")),
        };
        let all = format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        );
        if o.status.code() != Some(1) {
            return Some(format!(
                "expected an error, but `lee check` exited with {:?}\n{all}",
                o.status.code()
            ));
        }
        let missing: Vec<&String> = errors.iter().filter(|e| !all.contains(*e)).collect();
        if !missing.is_empty() {
            let list: Vec<String> = missing.iter().map(|m| format!("  {m}")).collect();
            return Some(format!(
                "the errors lack:\n{}\n--- errors\n{all}",
                list.join("\n")
            ));
        }
        return None;
    }
    let o = match lee("run") {
        Ok(o) => o,
        Err(e) => return Some(format!("cannot run lee: {e}")),
    };
    let out = String::from_utf8_lossy(&o.stdout);
    let err = String::from_utf8_lossy(&o.stderr);
    if !o.status.success() {
        return Some(format!(
            "`lee run` exited with {:?}\n{out}{err}",
            o.status.code()
        ));
    }
    let want = directives(&src, "expect");
    if want.is_empty() {
        return None;
    }
    let got: Vec<&str> = out.lines().collect();
    if got == want.iter().map(|s| s.as_str()).collect::<Vec<_>>() {
        return None;
    }
    Some(diff(&want, &got))
}

/// The expected and actual output, line by line, marking where they differ.
fn diff(want: &[String], got: &[&str]) -> String {
    let mut s = String::from("output differs (- expected, + got):\n");
    for i in 0..want.len().max(got.len()) {
        match (want.get(i), got.get(i)) {
            (Some(w), Some(g)) if w == g => s.push_str(&format!("  {w}\n")),
            (w, g) => {
                if let Some(w) = w {
                    s.push_str(&format!("- {w}\n"));
                }
                if let Some(g) = g {
                    s.push_str(&format!("+ {g}\n"));
                }
            }
        }
    }
    s
}

pub fn main(args: &[String]) -> ExitCode {
    let mut jobs = std::env::var("LEE_TEST_JOBS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map_or(2, |n| n.get())
                .min(4)
        });
    let mut paths = Vec::new();
    let mut filter = None;
    let mut ffi: Vec<String> = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-j" => match it.next().and_then(|n| n.parse::<usize>().ok()) {
                Some(n) if n > 0 => jobs = n,
                _ => {
                    eprintln!("lee test: `-j` needs a positive number\n{USAGE}");
                    return ExitCode::from(2);
                }
            },
            "--ffi" => match it.next() {
                // Absolute, as each test runs in its own directory's terms.
                Some(l) => ffi.push(
                    std::fs::canonicalize(l)
                        .map(|p| p.to_string_lossy().into_owned())
                        .unwrap_or_else(|_| l.clone()),
                ),
                None => {
                    eprintln!("lee test: `--ffi` needs a file\n{USAGE}");
                    return ExitCode::from(2);
                }
            },
            s if s.starts_with('-') => {
                eprintln!("lee test: unknown option `{s}`\n{USAGE}");
                return ExitCode::from(2);
            }
            s if Path::new(s).exists() => paths.push(PathBuf::from(s)),
            s if filter.is_none() => filter = Some(s.to_string()),
            s => {
                eprintln!("lee test: no such file or directory: {s}");
                return ExitCode::from(2);
            }
        }
    }
    let mut files = Vec::new();
    if paths.is_empty() {
        match crate::project::find() {
            Some(Ok(p)) => {
                // The project itself must check.
                let exe = std::env::current_exe().unwrap_or_else(|_| "lee".into());
                let o = Command::new(&exe).arg("check").arg(p.main_file()).output();
                match o {
                    Ok(o) if o.status.success() => {}
                    Ok(o) => {
                        print!("{}", String::from_utf8_lossy(&o.stdout));
                        eprint!("{}", String::from_utf8_lossy(&o.stderr));
                        eprintln!("lee test: {} does not check", p.main);
                        return ExitCode::from(1);
                    }
                    Err(e) => {
                        eprintln!("lee test: cannot run lee: {e}");
                        return ExitCode::from(2);
                    }
                }
                collect(&p.root.join("tests"), &mut files);
            }
            Some(Err(e)) => {
                eprintln!("lee test: {e}");
                return ExitCode::from(2);
            }
            None => {
                eprintln!("lee test: not in a project; give test files or directories\n{USAGE}");
                return ExitCode::from(2);
            }
        }
    } else {
        for p in &paths {
            collect(p, &mut files);
        }
    }
    if let Some(f) = &filter {
        files.retain(|p| p.to_string_lossy().contains(f.as_str()));
    }
    let exe = std::env::current_exe().unwrap_or_else(|_| "lee".into());
    let start = std::time::Instant::now();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results = std::sync::Mutex::new(vec![None; files.len()]);
    let print = std::sync::Mutex::new(());
    std::thread::scope(|sc| {
        for _ in 0..jobs.min(files.len()).max(1) {
            sc.spawn(|| loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                let Some(f) = files.get(i) else { break };
                let r = run_one(&exe, f, &ffi);
                {
                    let _g = print.lock().unwrap();
                    let verdict = if r.is_none() { "ok" } else { "FAILED" };
                    println!("test {} ... {verdict}", show(f));
                }
                results.lock().unwrap()[i] = Some(r);
            });
        }
    });
    let results = results.into_inner().unwrap();
    let failed: Vec<(&PathBuf, String)> = files
        .iter()
        .zip(results)
        .filter_map(|(f, r)| r.flatten().map(|m| (f, m)))
        .collect();
    for (f, m) in &failed {
        println!("\n---- {} ----\n{}", show(f), m.trim_end());
    }
    let secs = start.elapsed().as_secs_f64();
    let verdict = if failed.is_empty() { "ok" } else { "FAILED" };
    println!(
        "\ntest result: {verdict}. {} passed; {} failed; finished in {secs:.2}s",
        files.len() - failed.len(),
        failed.len()
    );
    if failed.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
