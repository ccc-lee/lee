//! `lee self update`: replaces this executable with the one from the
//! latest GitHub release (what `install.sh` installs), using `curl` and
//! `tar`. An executable installed by cargo is updated by cargo instead.

use std::path::Path;
use std::process::{Command, ExitCode};

const REPO: &str = "ccc2027/lee";

fn run(cmd: &mut Command) -> Result<Vec<u8>, String> {
    let o = cmd
        .output()
        .map_err(|e| format!("cannot run {:?}: {e}", cmd.get_program()))?;
    if !o.status.success() {
        return Err(format!(
            "{:?} failed: {}",
            cmd.get_program(),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(o.stdout)
}

/// The tag of the latest release, `vX.Y.Z`.
fn latest() -> Result<String, String> {
    let body = run(Command::new("curl").args([
        "-fsSL",
        &format!("https://api.github.com/repos/{REPO}/releases/latest"),
    ]))
    .map_err(|e| {
        if e.contains("404") {
            format!("{REPO} has no release yet")
        } else {
            e
        }
    })?;
    let body = String::from_utf8_lossy(&body);
    let i = body.find("\"tag_name\"").ok_or("no release found")?;
    let rest = &body[i + "\"tag_name\"".len()..];
    let a = rest.find('"').ok_or("no release found")? + 1;
    let b = rest[a..].find('"').ok_or("no release found")? + a;
    Ok(rest[a..b].to_string())
}

/// `v0.137` and `v0.137.0` are the same version: compare the numbers,
/// missing ones being 0.
fn same_version(a: &str, b: &str) -> bool {
    let nums = |s: &str| -> Vec<u64> {
        let mut v: Vec<u64> = s
            .trim_start_matches('v')
            .split('.')
            .map(|p| p.parse().unwrap_or(u64::MAX))
            .collect();
        while v.len() < 3 {
            v.push(0);
        }
        v
    };
    nums(a) == nums(b)
}

fn update(check_only: bool) -> Result<String, String> {
    let exe = std::env::current_exe()
        .and_then(|e| e.canonicalize())
        .map_err(|e| format!("cannot find this executable: {e}"))?;
    let current = format!("v{}", env!("CARGO_PKG_VERSION"));
    let tag = latest()?;
    if same_version(&tag, &current) {
        return Ok(format!("lee {current} is the latest"));
    }
    if check_only {
        return Ok(format!(
            "lee {tag} is out (this is {current}): lee self update"
        ));
    }
    if exe.components().any(|c| c.as_os_str() == ".cargo") {
        return Err(format!(
            "this lee was installed by cargo: run `cargo install lee` to get {tag}"
        ));
    }
    let target = env!("LEE_TARGET");
    let name = format!("lee-{tag}-{target}");
    let url = format!("https://github.com/{REPO}/releases/download/{tag}/{name}.tar.gz");
    let dir = exe.parent().unwrap_or(Path::new("."));
    let tmp = dir.join(format!(".lee-update-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).map_err(|e| format!("cannot write in {}: {e}", dir.display()))?;
    let r = (|| {
        let tgz = tmp.join("lee.tar.gz");
        eprintln!("downloading {url}");
        run(Command::new("curl")
            .arg("-fsSL")
            .arg(&url)
            .arg("-o")
            .arg(&tgz))?;
        run(Command::new("tar").arg("xzf").arg(&tgz).arg("-C").arg(&tmp))?;
        let new = tmp.join(&name).join("lee");
        // The new executable must run before it replaces this one.
        let v = run(Command::new(&new).arg("version"))?;
        let staged = dir.join(".lee-new");
        std::fs::copy(&new, &staged).map_err(|e| e.to_string())?;
        std::fs::rename(&staged, &exe)
            .map_err(|e| format!("cannot replace {}: {e}", exe.display()))?;
        Ok(format!(
            "updated {} to {}",
            exe.display(),
            String::from_utf8_lossy(&v).trim()
        ))
    })();
    let _ = std::fs::remove_dir_all(&tmp);
    r
}

pub fn main(args: &[String]) -> ExitCode {
    let check = match args {
        [u] if u == "update" => false,
        [u, c] if u == "update" && c == "--check" => true,
        _ => {
            eprintln!("usage: lee self update [--check]");
            return ExitCode::from(2);
        }
    };
    match update(check) {
        Ok(m) => {
            println!("{m}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("lee self update: {e}");
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn same_version() {
        assert!(super::same_version("v0.137", "v0.137.0"));
        assert!(super::same_version("v1.0", "v1.0.0"));
        assert!(!super::same_version("v0.138", "v0.137.0"));
        assert!(!super::same_version("v1.0.1", "v1.0.0"));
    }
}
