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
    /// `version`, `description` and `repository` under `[package]`: what
    /// `lee publish` puts in the registry.
    pub version: String,
    pub description: String,
    pub repository: Option<String>,
    /// `[dependencies]`, in file order.
    pub deps: Vec<Dep>,
    /// `[ffi]`: `build`, what `lee build` adds to the C compiler's command
    /// line (`--ffi`: libraries, `-framework X`, `-Wl,…`), and `run`, the
    /// libraries or `.c` files `lee run` loads; paths relative to `root`.
    pub ffi_build: Vec<String>,
    pub ffi_run: Vec<String>,
    /// `[ffi] optional = true`: entries naming files that do not exist are
    /// left out (a C function from them is then missing when called), so a
    /// program using only part of the package needs only that part built
    /// (leedb #4).
    pub ffi_optional: bool,
}

impl Project {
    /// `[ffi]` entries with relative paths made absolute: an entry that
    /// is not an option (`-…`) and names a file or directory under `root`.
    pub fn ffi_paths(&self, entries: &[String]) -> Vec<String> {
        entries
            .iter()
            .filter(|e| {
                // Optional: a path (not an option) that names nothing is left out.
                !self.ffi_optional
                    || e.starts_with('-')
                    || self.root.join(e).exists()
                    || Path::new(e).exists()
                    || !(e.contains('/')
                        || e.ends_with(".c")
                        || e.ends_with(".a")
                        || e.ends_with(".so")
                        || e.ends_with(".dylib"))
            })
            .map(|e| {
                let p = self.root.join(e);
                if !e.starts_with('-') && !Path::new(e).is_absolute() && p.exists() {
                    p.to_string_lossy().into_owned()
                } else {
                    e.clone()
                }
            })
            .collect()
    }
}

/// `["a", "b"]`: the strings.
fn string_array(v: &str) -> Option<Vec<String>> {
    let v = v.trim().strip_prefix('[')?.strip_suffix(']')?;
    let mut out = Vec::new();
    let mut rest = v.trim();
    while !rest.is_empty() {
        let r = rest.strip_prefix('"')?;
        let end = r.find('"')?;
        out.push(r[..end].to_string());
        rest = r[end + 1..].trim_start();
        rest = rest.strip_prefix(',').unwrap_or(rest).trim_start();
    }
    Some(out)
}

/// A dependency: `name = { path = "..." }` or
/// `name = { git = "URL", tag = "..." }` (or `rev`, or `branch`).
#[derive(Clone, Debug, PartialEq)]
pub struct Dep {
    pub name: String,
    pub source: Source,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Source {
    Path(String),
    Git {
        url: String,
        /// `tag`, `rev` or `branch`, and its value; none means the
        /// repository's default branch.
        spec: Option<(String, String)>,
    },
}

impl Source {
    /// As in `lee.toml`.
    pub fn toml(&self) -> String {
        match self {
            Source::Path(p) => format!("{{ path = \"{p}\" }}"),
            Source::Git { url, spec: None } => format!("{{ git = \"{url}\" }}"),
            Source::Git {
                url,
                spec: Some((k, v)),
            } => format!("{{ git = \"{url}\", {k} = \"{v}\" }}"),
        }
    }
}

/// `"text"` without its quotes.
fn unquote(v: &str) -> Option<String> {
    let v = v.trim();
    (v.len() >= 2 && v.starts_with('"') && v.ends_with('"')).then(|| v[1..v.len() - 1].to_string())
}

/// `{ k = "v", ... }`.
fn inline_table(v: &str) -> Option<Vec<(String, String)>> {
    let v = v.trim().strip_prefix('{')?.strip_suffix('}')?;
    let mut out = Vec::new();
    for part in v.split(',') {
        if part.trim().is_empty() {
            continue;
        }
        let (k, v) = part.split_once('=')?;
        out.push((k.trim().to_string(), unquote(v)?));
    }
    Some(out)
}

fn parse_dep(name: &str, v: &str) -> Result<Dep, String> {
    if !valid_dep_name(name) {
        return Err(format!(
            "`{name}` is not a valid dependency name: it is the prefix of its modules \
             (`import {name}.Module`), so use a letter, then letters, digits or `_`"
        ));
    }
    let t = inline_table(v).ok_or_else(|| {
        format!("`{name}`: expected `{{ path = \"...\" }}` or `{{ git = \"...\" }}`")
    })?;
    let get = |k: &str| t.iter().find(|(a, _)| a == k).map(|(_, b)| b.clone());
    for (k, _) in &t {
        if !["path", "git", "tag", "rev", "branch"].contains(&k.as_str()) {
            return Err(format!("`{name}`: unknown key `{k}`"));
        }
    }
    let source = match (get("path"), get("git")) {
        (Some(p), None) => Source::Path(p),
        (None, Some(url)) => {
            let specs: Vec<(String, String)> = ["tag", "rev", "branch"]
                .iter()
                .filter_map(|k| get(k).map(|v| (k.to_string(), v)))
                .collect();
            if specs.len() > 1 {
                return Err(format!("`{name}`: give one of `tag`, `rev` and `branch`"));
            }
            Source::Git {
                url,
                spec: specs.into_iter().next(),
            }
        }
        _ => return Err(format!("`{name}`: give `path` or `git`")),
    };
    Ok(Dep {
        name: name.to_string(),
        source,
    })
}

/// A dependency name: the prefix of its modules, so an identifier.
pub fn valid_dep_name(name: &str) -> bool {
    let mut cs = name.chars();
    cs.next().is_some_and(|c| c.is_ascii_alphabetic())
        && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The project in `root` (which holds a `lee.toml`).
pub fn load_at(root: &Path) -> Result<Project, String> {
    load(root)
}

/// Adds or replaces `[dependencies]`' line for `dep` in the manifest.
pub fn write_dep(root: &Path, dep: &Dep) -> Result<(), String> {
    edit_deps(
        root,
        &dep.name,
        Some(format!("{} = {}", dep.name, dep.source.toml())),
    )
}

/// Removes `[dependencies]`' line for `name`; an error if there is none.
pub fn remove_dep(root: &Path, name: &str) -> Result<(), String> {
    edit_deps(root, name, None)
}

fn edit_deps(root: &Path, name: &str, line: Option<String>) -> Result<(), String> {
    let path = root.join(MANIFEST);
    let text = std::fs::read_to_string(&path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let mut lines: Vec<String> = text.lines().map(String::from).collect();
    let mut section = String::new();
    let (mut found, mut deps_end) = (None, None);
    for (i, l) in lines.iter().enumerate() {
        let t = l.split('#').next().unwrap_or("").trim();
        if t.starts_with('[') && t.ends_with(']') {
            section = t[1..t.len() - 1].trim().to_string();
            if section == "dependencies" {
                deps_end = Some(i + 1);
            }
            continue;
        }
        if section == "dependencies" {
            if !t.is_empty() {
                deps_end = Some(i + 1);
            }
            if t.split_once('=').is_some_and(|(k, _)| k.trim() == name) {
                found = Some(i);
            }
        }
    }
    match (found, line) {
        (Some(i), Some(l)) => lines[i] = l,
        (Some(i), None) => {
            lines.remove(i);
        }
        (None, None) => return Err(format!("`{name}` is not a dependency")),
        (None, Some(l)) => match deps_end {
            Some(e) => lines.insert(e, l),
            None => {
                if lines.last().is_some_and(|l| !l.trim().is_empty()) {
                    lines.push(String::new());
                }
                lines.push("[dependencies]".into());
                lines.push(l);
            }
        },
    }
    let mut out = lines.join("\n");
    out.push('\n');
    std::fs::write(&path, out).map_err(|e| format!("cannot write {}: {e}", path.display()))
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
    let (mut name, mut main, mut version, mut description, mut repository) =
        (None, None, None, None, None);
    let mut deps = Vec::new();
    let (mut ffi_build, mut ffi_run) = (Vec::new(), Vec::new());
    let mut ffi_optional = false;
    for (i, line) in text.lines().enumerate() {
        let line = line.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line[1..line.len() - 1].trim().to_string();
            continue;
        }
        if section == "dependencies" {
            let (k, v) = line.split_once('=').ok_or_else(|| {
                format!("{}:{}: expected `name = {{ ... }}`", path.display(), i + 1)
            })?;
            let d =
                parse_dep(k.trim(), v).map_err(|e| format!("{}:{}: {e}", path.display(), i + 1))?;
            if deps.iter().any(|x: &Dep| x.name == d.name) {
                return Err(format!("{}:{}: `{}` twice", path.display(), i + 1, d.name));
            }
            deps.push(d);
            continue;
        }
        if section == "ffi" {
            let (k, v) = line.split_once('=').ok_or_else(|| {
                format!(
                    "{}:{}: expected `build = [\"...\"]` or `run = [\"...\"]`",
                    path.display(),
                    i + 1
                )
            })?;
            if k.trim() == "optional" {
                ffi_optional = match v.trim() {
                    "true" => true,
                    "false" => false,
                    _ => {
                        return Err(format!(
                            "{}:{}: `optional` is `true` or `false`",
                            path.display(),
                            i + 1
                        ))
                    }
                };
                continue;
            }
            let v = string_array(v).ok_or_else(|| {
                format!(
                    "{}:{}: expected a list of strings on one line",
                    path.display(),
                    i + 1
                )
            })?;
            match k.trim() {
                "build" => ffi_build = v,
                "run" => ffi_run = v,
                k => {
                    return Err(format!(
                        "{}:{}: unknown key `{k}` under [ffi] (`build`, `run`, `optional`)",
                        path.display(),
                        i + 1
                    ))
                }
            }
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
            "version" => version = Some(v),
            "description" => description = Some(v),
            "repository" => repository = Some(v),
            _ => {}
        }
    }
    let name = name.ok_or_else(|| format!("{}: no `name` under [package]", path.display()))?;
    Ok(Project {
        root: root.to_path_buf(),
        name,
        main: main.unwrap_or_else(|| "src/Main.lee".into()),
        version: version.unwrap_or_else(|| "0.1.0".into()),
        description: description.unwrap_or_default(),
        repository,
        deps,
        ffi_build,
        ffi_run,
        ffi_optional,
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
/// `lib`: a library (`src/Lib.lee`, no `main`), for other projects to
/// depend on.
pub fn create(dir: &Path, name: &str, lib: bool) -> Result<(), String> {
    if !valid_name(name) {
        return Err(format!(
            "`{name}` is not a valid project name: use a letter, then letters, digits, `-` or `_`"
        ));
    }
    let manifest = dir.join(MANIFEST);
    let main_rel = if lib { "src/Lib.lee" } else { "src/Main.lee" };
    let main = dir.join(main_rel);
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
        &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nmain = \"{main_rel}\"\n"),
    )?;
    if lib {
        w(
            &main,
            "/-- Twice `n`. -/\ndef double (n : Nat) : Nat := 2 * n\n\n\
             theorem double_two : double 2 = 4 unfolding double := rfl\n",
        )?;
    } else {
        w(
            &main,
            &format!("def main : IO Unit :=\n  IO.println \"Hello from {name}!\"\n"),
        )?;
    }
    std::fs::create_dir_all(dir.join("tests"))
        .map_err(|e| format!("cannot create {}: {e}", dir.join("tests").display()))?;
    let test = dir.join("tests").join("Basic.lee");
    if !test.exists() {
        w(
            &test,
            if lib {
                "-- `lee test` runs every file in tests/: it must check, run, and print\n\
                 -- the `-- expect:` lines (or fail with the `-- error:` lines).\n\n\
                 import Lib\n\n\
                 #eval double 21\n\
                 -- expect: 42\n"
            } else {
                "-- `lee test` runs every file in tests/: it must check, run, and print\n\
                 -- the `-- expect:` lines (or fail with the `-- error:` lines).\n\n\
                 def double (n : Nat) : Nat := 2 * n\n\n\
                 theorem double_two : double 2 = 4 unfolding double := rfl\n\n\
                 #eval double 21\n\
                 -- expect: 42\n"
            },
        )?;
    }
    let ignore = dir.join(".gitignore");
    if !ignore.exists() {
        w(&ignore, "/build/\n")?;
    }
    Ok(())
}
