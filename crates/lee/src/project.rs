//! Projects: a directory with a `lee.toml`, made by `lee new` or
//! `lee init`. Without a file, `lee check`, `run`, `build` and the others
//! work on the project around the current directory: its main file, and
//! for `build` the executable `build/NAME`.
//!
//! `lee.toml` is read line by line, only `key = "value"` lines under
//! `[package]`:
//!
//! ```toml
//! [package]
//! name = "hello"
//! version = "0.1.0"
//! main = "src/Main.lee"
//! ```

use std::path::{Path, PathBuf};

pub const MANIFEST: &str = "lee.toml";

pub struct Project {
    pub root: PathBuf,
    pub name: String,
    pub main: String,
}

impl Project {
    /// The main file, as a path from the current directory.
    pub fn main_file(&self) -> String {
        self.root.join(&self.main).to_string_lossy().into_owned()
    }

    /// Where `lee build` puts the executable.
    pub fn out(&self) -> String {
        self.root
            .join("build")
            .join(&self.name)
            .to_string_lossy()
            .into_owned()
    }
}

/// The project around the current directory: the nearest `lee.toml` in it
/// or above it. `None` when there is none.
pub fn find() -> Option<Result<Project, String>> {
    let cwd = std::env::current_dir().ok()?;
    let root = cwd.ancestors().find(|d| d.join(MANIFEST).is_file())?;
    Some(load(root))
}

fn load(root: &Path) -> Result<Project, String> {
    let path = root.join(MANIFEST);
    let text = std::fs::read_to_string(&path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let mut section = String::new();
    let (mut name, mut main) = (None, None);
    for (i, line) in text.lines().enumerate() {
        let line = line.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line[1..line.len() - 1].trim().to_string();
            continue;
        }
        if section != "package" {
            continue;
        }
        let bad = || format!("{}:{}: expected `key = \"value\"`", path.display(), i + 1);
        let (k, v) = line.split_once('=').ok_or_else(bad)?;
        let v = v.trim();
        if v.len() < 2 || !v.starts_with('"') || !v.ends_with('"') {
            return Err(bad());
        }
        let v = v[1..v.len() - 1].to_string();
        match k.trim() {
            "name" => name = Some(v),
            "main" => main = Some(v),
            _ => {}
        }
    }
    let name = name.ok_or_else(|| format!("{}: no `name` under [package]", path.display()))?;
    Ok(Project {
        root: root.to_path_buf(),
        name,
        main: main.unwrap_or_else(|| "src/Main.lee".into()),
    })
}

/// A project name: a letter, then letters, digits, `-` and `_`.
fn valid_name(name: &str) -> bool {
    let mut cs = name.chars();
    cs.next().is_some_and(|c| c.is_ascii_alphabetic())
        && cs.all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
}

/// Writes a new project into `dir` (which may exist, but must not hold a
/// `lee.toml` or `src/Main.lee`).
pub fn create(dir: &Path, name: &str) -> Result<(), String> {
    if !valid_name(name) {
        return Err(format!(
            "`{name}` is not a valid project name: use a letter, then letters, digits, `-` or `_`"
        ));
    }
    let manifest = dir.join(MANIFEST);
    let main = dir.join("src").join("Main.lee");
    for p in [&manifest, &main] {
        if p.exists() {
            return Err(format!("{} already exists", p.display()));
        }
    }
    let w = |p: &Path, s: &str| {
        std::fs::write(p, s).map_err(|e| format!("cannot write {}: {e}", p.display()))
    };
    std::fs::create_dir_all(dir.join("src"))
        .map_err(|e| format!("cannot create {}: {e}", dir.join("src").display()))?;
    w(
        &manifest,
        &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nmain = \"src/Main.lee\"\n"),
    )?;
    w(
        &main,
        &format!("def main : IO Unit :=\n  IO.println \"Hello from {name}!\"\n"),
    )?;
    std::fs::create_dir_all(dir.join("tests"))
        .map_err(|e| format!("cannot create {}: {e}", dir.join("tests").display()))?;
    let test = dir.join("tests").join("Basic.lee");
    if !test.exists() {
        w(
            &test,
            "-- `lee test` runs every file in tests/: it must check, run, and print\n\
             -- the `-- expect:` lines (or fail with the `-- error:` lines).\n\n\
             def double (n : Nat) : Nat := 2 * n\n\n\
             theorem double_two : double 2 = 4 unfolding double := rfl\n\n\
             #eval double 21\n\
             -- expect: 42\n",
        )?;
    }
    let ignore = dir.join(".gitignore");
    if !ignore.exists() {
        w(&ignore, "/build/\n")?;
    }
    Ok(())
}
