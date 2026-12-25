//! Dependencies: `[dependencies]` in `lee.toml`, a path or a git
//! repository (with a `tag`, `rev` or `branch`). Each is a Lee project;
//! its modules are imported with its name as prefix (`import json` is its
//! main file, `import json.Parse` its `Parse.lee`), through
//! `LEE_PACKAGES` (see `lee_elab::decls`).
//!
//! A git dependency is checked out once per commit in
//! `~/.lee/git/checkouts/`, and the commit is kept in `lee.lock`, so that
//! a project builds the same until `lee update`. Dependencies of
//! dependencies are resolved too; a name must mean one package.

use crate::project::{self, Dep, Project, Source};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const LOCK: &str = "lee.lock";

/// A resolved dependency.
pub struct Resolved {
    pub name: String,
    pub root: PathBuf,
    pub main_file: PathBuf,
    /// How it was found, for `lee tree`: the path, or `URL@commit`.
    pub source: String,
    /// The packages it depends on (names).
    pub deps: Vec<String>,
}

/// `lee.lock`: for each git dependency, its URL and commit.
#[derive(Default, PartialEq)]
struct Lock {
    git: BTreeMap<String, (String, String)>,
}

fn read_lock(root: &Path) -> Lock {
    let mut lock = Lock::default();
    let Ok(text) = std::fs::read_to_string(root.join(LOCK)) else {
        return lock;
    };
    let (mut name, mut url, mut commit) = (None, None, None);
    let mut flush = |n: &mut Option<String>, u: &mut Option<String>, c: &mut Option<String>| {
        if let (Some(n), Some(u), Some(c)) = (n.take(), u.take(), c.take()) {
            lock.git.insert(n, (u, c));
        }
    };
    for l in text.lines() {
        let l = l.trim();
        if l == "[[package]]" {
            flush(&mut name, &mut url, &mut commit);
            continue;
        }
        let Some((k, v)) = l.split_once('=') else {
            continue;
        };
        let v = v.trim().trim_matches('"').to_string();
        match k.trim() {
            "name" => name = Some(v),
            "git" => url = Some(v),
            "commit" => commit = Some(v),
            _ => {}
        }
    }
    flush(&mut name, &mut url, &mut commit);
    lock
}

fn write_lock(root: &Path, lock: &Lock) -> Result<(), String> {
    let path = root.join(LOCK);
    if lock.git.is_empty() {
        if path.exists() {
            std::fs::remove_file(&path)
                .map_err(|e| format!("cannot remove {}: {e}", path.display()))?;
        }
        return Ok(());
    }
    let mut s = String::from("# Written by `lee`: the commit of each git dependency.\n");
    for (n, (u, c)) in &lock.git {
        s.push_str(&format!(
            "\n[[package]]\nname = \"{n}\"\ngit = \"{u}\"\ncommit = \"{c}\"\n"
        ));
    }
    std::fs::write(&path, s).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

fn git(dir: Option<&Path>, args: &[&str]) -> Result<String, String> {
    let mut c = Command::new("git");
    if let Some(d) = dir {
        c.arg("-C").arg(d);
    }
    let o = c
        .args(args)
        .output()
        .map_err(|e| format!("cannot run git: {e} (git dependencies need git)"))?;
    if !o.status.success() {
        return Err(format!(
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
}

fn hex16(s: &str) -> String {
    let mut h: u64 = 0xcbf29ce484222325;
    for b in s.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    format!("{h:016x}")
}

/// The checkout of `url` at `commit`, cloned when missing. With no commit,
/// clones and resolves `spec` (or the default branch) to one.
fn checkout(
    url: &str,
    spec: Option<&(String, String)>,
    commit: Option<&str>,
) -> Result<(PathBuf, String), String> {
    let data = crate::toolchain::data_dir().ok_or("no home directory: set HOME or LEE_DATA_DIR")?;
    let base = data.join("git/checkouts").join(hex16(url));
    if let Some(c) = commit {
        let d = base.join(c);
        if d.join(project::MANIFEST).is_file() {
            return Ok((d, c.to_string()));
        }
    }
    std::fs::create_dir_all(&base).map_err(|e| format!("cannot create {}: {e}", base.display()))?;
    let tmp = base.join(format!(".clone-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    eprintln!("    fetching {url}");
    let t = tmp.to_string_lossy().into_owned();
    git(None, &["clone", "--quiet", url, &t])?;
    let want = match (commit, spec) {
        (Some(c), _) => c.to_string(),
        (None, None) => "HEAD".into(),
        (None, Some((k, v))) if k == "branch" => format!("origin/{v}"),
        (None, Some((_, v))) => v.clone(),
    };
    let r = (|| {
        let c = git(
            Some(&tmp),
            &["rev-parse", "--verify", &format!("{want}^{{commit}}")],
        )
        .map_err(|_| format!("{url}: no commit, tag or branch `{want}`"))?;
        git(Some(&tmp), &["checkout", "--quiet", "--detach", &c])?;
        Ok::<_, String>(c)
    })();
    let c = match r {
        Ok(c) => c,
        Err(e) => {
            let _ = std::fs::remove_dir_all(&tmp);
            return Err(e);
        }
    };
    let d = base.join(&c);
    if d.exists() {
        let _ = std::fs::remove_dir_all(&tmp);
    } else {
        std::fs::rename(&tmp, &d).map_err(|e| format!("cannot move the checkout: {e}"))?;
    }
    Ok((d, c))
}

/// Resolves the project's dependencies, all the way down. `update`: git
/// dependencies with these names (all, when empty) ignore the lock.
/// Writes `lee.lock` when it changes.
pub fn resolve(p: &Project, update: Option<&[String]>) -> Result<Vec<Resolved>, String> {
    let old = read_lock(&p.root);
    let mut lock = Lock::default();
    let mut out: Vec<Resolved> = Vec::new();
    // (dependency, the directory its path is relative to, who wants it)
    let mut queue: Vec<(Dep, PathBuf, String)> = p
        .deps
        .iter()
        .map(|d| (d.clone(), p.root.clone(), p.name.clone()))
        .collect();
    let mut i = 0;
    while i < queue.len() {
        let (d, base, who) = queue[i].clone();
        i += 1;
        let (root, source) = match &d.source {
            Source::Path(rel) => {
                let r = base.join(rel);
                let r = r.canonicalize().map_err(|e| {
                    format!("dependency `{}` of {who}: {}: {e}", d.name, r.display())
                })?;
                (r.clone(), r.display().to_string())
            }
            Source::Git { url, spec } => {
                let fresh = update.is_some_and(|u| u.is_empty() || u.contains(&d.name));
                let locked = old
                    .git
                    .get(&d.name)
                    .filter(|(u, _)| u == url && !fresh)
                    .map(|(_, c)| c.as_str());
                let (r, c) = checkout(url, spec.as_ref(), locked)
                    .map_err(|e| format!("dependency `{}` of {who}: {e}", d.name))?;
                lock.git.insert(d.name.clone(), (url.clone(), c.clone()));
                (r, format!("{url}@{}", &c[..c.len().min(12)]))
            }
        };
        if let Some(prev) = out.iter().find(|r| r.name == d.name) {
            if prev.root != root {
                return Err(format!(
                    "two packages named `{}`: {} and {}",
                    d.name, prev.source, source
                ));
            }
            continue;
        }
        if !root.join(project::MANIFEST).is_file() {
            return Err(format!(
                "dependency `{}` of {who}: {} has no {}",
                d.name,
                root.display(),
                project::MANIFEST
            ));
        }
        let sub = project::load_at(&root).map_err(|e| format!("dependency `{}`: {e}", d.name))?;
        for sd in &sub.deps {
            queue.push((sd.clone(), root.clone(), d.name.clone()));
        }
        out.push(Resolved {
            name: d.name.clone(),
            main_file: PathBuf::from(sub.main_file()),
            root,
            source,
            deps: sub.deps.iter().map(|x| x.name.clone()).collect(),
        });
    }
    if lock != old {
        write_lock(&p.root, &lock)?;
    }
    Ok(out)
}

/// Sets `LEE_PACKAGES` for the project around the current directory.
/// The `[ffi]` entries of the project and its dependencies (`build`,
/// `run`), set by `setup`.
static FFI: std::sync::OnceLock<(Vec<String>, Vec<String>)> = std::sync::OnceLock::new();

/// What `lee build` adds to the C compiler's command line from `lee.toml`.
pub fn ffi_build() -> Vec<String> {
    FFI.get().map(|f| f.0.clone()).unwrap_or_default()
}

/// The libraries `lee run` loads from `lee.toml`.
pub fn ffi_run() -> Vec<String> {
    FFI.get().map(|f| f.1.clone()).unwrap_or_default()
}

pub fn setup() -> Result<(), String> {
    let Some(p) = project::find() else {
        return Ok(());
    };
    let p = p?;
    let (mut fb, mut fr) = (p.ffi_paths(&p.ffi_build), p.ffi_paths(&p.ffi_run));
    if p.deps.is_empty() {
        let _ = FFI.set((fb, fr));
        return Ok(());
    }
    let rs = resolve(&p, None)?;
    // A dependency's `[ffi]` comes along (`lee add leegui`, then `lee build`).
    for r in &rs {
        if let Ok(d) = project::load_at(&r.root) {
            fb.extend(d.ffi_paths(&d.ffi_build));
            fr.extend(d.ffi_paths(&d.ffi_run));
        }
    }
    let _ = FFI.set((fb, fr));
    let v: Vec<String> = rs
        .iter()
        .map(|r| {
            let src = r.main_file.parent().unwrap_or(&r.root);
            format!("{}={}={}", r.name, src.display(), r.main_file.display())
        })
        .collect();
    std::env::set_var("LEE_PACKAGES", v.join(";"));
    Ok(())
}

fn in_project() -> Result<Project, String> {
    match project::find() {
        Some(p) => p,
        None => Err(format!(
            "not in a project ({} here or above)",
            project::MANIFEST
        )),
    }
}

/// `lee add NAME --path P | --git URL [--tag T | --rev R | --branch B]`.
pub fn add(args: &[String]) -> Result<(), String> {
    let usage = "usage: lee add NAME [--version V] | NAME --path DIR | NAME --git URL [--tag T | --rev R | --branch B]";
    let [name, rest @ ..] = args else {
        return Err(usage.into());
    };
    if !project::valid_dep_name(name) {
        return Err(format!(
            "`{name}` is not a valid dependency name: use a letter, then letters, digits or `_`"
        ));
    }
    let p = in_project()?;
    let mut it = rest.iter();
    let (mut path, mut url, mut spec, mut version) = (None, None, None, None);
    while let Some(a) = it.next() {
        let v = it.next().ok_or(usage)?.clone();
        match a.as_str() {
            "--path" => path = Some(v),
            "--git" => url = Some(v),
            "--version" => version = Some(v),
            "--tag" | "--rev" | "--branch" if spec.is_none() => {
                spec = Some((a[2..].to_string(), v))
            }
            _ => return Err(usage.into()),
        }
    }
    let source = match (path, url) {
        (None, None) if spec.is_none() => crate::registry::lookup(name, version.as_deref())?,
        _ if version.is_some() => return Err(usage.into()),
        (Some(p), None) if spec.is_none() => Source::Path(p),
        (None, Some(url)) => Source::Git { url, spec },
        _ => return Err(usage.into()),
    };
    let dep = Dep {
        name: name.clone(),
        source,
    };
    let manifest = p.root.join(project::MANIFEST);
    let before = std::fs::read_to_string(&manifest).map_err(|e| e.to_string())?;
    project::write_dep(&p.root, &dep)?;
    // Check that it resolves; put the manifest back when it does not.
    let p2 = project::load_at(&p.root)?;
    if let Err(e) = resolve(&p2, Some(std::slice::from_ref(name))) {
        let _ = std::fs::write(&manifest, before);
        return Err(e);
    }
    println!("added `{name}`: import {name} (its main file) or {name}.Module");
    Ok(())
}

pub fn remove(args: &[String]) -> Result<(), String> {
    let [name] = args else {
        return Err("usage: lee remove NAME".into());
    };
    let p = in_project()?;
    project::remove_dep(&p.root, name)?;
    resolve(&project::load_at(&p.root)?, None)?;
    println!("removed `{name}`");
    Ok(())
}

pub fn update(args: &[String]) -> Result<(), String> {
    let p = in_project()?;
    for n in args {
        if !p.deps.iter().any(|d| &d.name == n) {
            return Err(format!("`{n}` is not a dependency"));
        }
    }
    let rs = resolve(&p, Some(args))?;
    for r in rs {
        println!("{} {}", r.name, r.source);
    }
    Ok(())
}

pub fn tree() -> Result<(), String> {
    let p = in_project()?;
    let rs = resolve(&p, None)?;
    println!("{} ({})", p.name, p.root.display());
    fn show(rs: &[Resolved], names: &[String], depth: usize, seen: &mut Vec<String>) {
        for n in names {
            let Some(r) = rs.iter().find(|r| &r.name == n) else {
                continue;
            };
            let again = seen.contains(n);
            println!(
                "{}{} {}{}",
                "  ".repeat(depth),
                r.name,
                r.source,
                if again { " (*)" } else { "" }
            );
            if !again {
                seen.push(n.clone());
                show(rs, &r.deps, depth + 1, seen);
            }
        }
    }
    let top: Vec<String> = p.deps.iter().map(|d| d.name.clone()).collect();
    show(&rs, &top, 1, &mut Vec::new());
    Ok(())
}
