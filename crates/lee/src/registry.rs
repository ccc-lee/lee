//! The package registry: an index of published packages, each a name, a
//! version, the git repository and a description. A package's version
//! `X.Y.Z` is the tag `vX.Y.Z` of its repository, so `lee add NAME` adds a
//! git dependency on that tag. The index is a file (by default
//! `registry/index.toml` in Lee's repository; `LEE_REGISTRY` names another
//! file or an http(s) URL):
//!
//! ```toml
//! [[package]]
//! name = "shapes"
//! version = "0.1.0"
//! git = "https://github.com/someone/shapes"
//! description = "Areas of shapes"
//! ```

use crate::project::{self, Project};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const DEFAULT: &str = "https://raw.githubusercontent.com/ccc2027/lee/main/registry/index.toml";
/// Where to send a new entry for the default registry.
const SUBMIT: &str = "https://github.com/ccc2027/lee/edit/main/registry/index.toml";

#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub name: String,
    pub version: String,
    pub git: String,
    pub description: String,
}

impl Entry {
    pub fn toml(&self) -> String {
        format!(
            "[[package]]\nname = \"{}\"\nversion = \"{}\"\ngit = \"{}\"\ndescription = \"{}\"\n",
            self.name,
            self.version,
            self.git,
            self.description.replace('\\', "\\\\").replace('"', "\\\"")
        )
    }
}

fn source() -> String {
    std::env::var("LEE_REGISTRY")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| DEFAULT.into())
}

fn is_url(s: &str) -> bool {
    s.starts_with("http://") || s.starts_with("https://")
}

/// The index text. A URL is fetched with curl and kept in
/// `~/.lee/registry/index.toml`, which is used when the fetch fails.
fn fetch() -> Result<String, String> {
    let src = source();
    if !is_url(&src) {
        return std::fs::read_to_string(&src)
            .map_err(|e| format!("cannot read the registry {src}: {e}"));
    }
    let cache = crate::toolchain::data_dir()
        .unwrap_or_else(|| PathBuf::from(".lee"))
        .join("registry/index.toml");
    let got = Command::new("curl").args(["-fsSL", &src]).output();
    match got {
        Ok(o) if o.status.success() => {
            let text = String::from_utf8_lossy(&o.stdout).into_owned();
            if let Some(d) = cache.parent() {
                let _ = std::fs::create_dir_all(d);
            }
            let _ = std::fs::write(&cache, &text);
            Ok(text)
        }
        _ => std::fs::read_to_string(&cache).map_err(|_| {
            format!("cannot fetch the registry {src} (curl, network?), and no copy is cached")
        }),
    }
}

fn unquote(v: &str) -> String {
    let v = v.trim();
    let v = v
        .strip_prefix('"')
        .and_then(|v| v.strip_suffix('"'))
        .unwrap_or(v);
    v.replace("\\\"", "\"").replace("\\\\", "\\")
}

pub fn parse(text: &str) -> Vec<Entry> {
    let mut out = Vec::new();
    let mut cur: Option<Entry> = None;
    let empty = || Entry {
        name: String::new(),
        version: String::new(),
        git: String::new(),
        description: String::new(),
    };
    for l in text.lines() {
        let l = l.trim();
        if l == "[[package]]" {
            out.extend(cur.take());
            cur = Some(empty());
            continue;
        }
        let (Some(e), Some((k, v))) = (cur.as_mut(), l.split_once('=')) else {
            continue;
        };
        let v = unquote(v);
        match k.trim() {
            "name" => e.name = v,
            "version" => e.version = v,
            "git" => e.git = v,
            "description" => e.description = v,
            _ => {}
        }
    }
    out.extend(cur);
    out.retain(|e| !e.name.is_empty() && !e.git.is_empty() && version_key(&e.version).is_some());
    out
}

/// `X.Y.Z` as numbers, for ordering.
fn version_key(v: &str) -> Option<Vec<u64>> {
    let k: Option<Vec<u64>> = v.split('.').map(|p| p.parse().ok()).collect();
    k.filter(|k| (1..=3).contains(&k.len()))
}

/// The newest version of each package, by name.
fn latest(entries: &[Entry]) -> Vec<&Entry> {
    let mut by: std::collections::BTreeMap<&str, &Entry> = Default::default();
    for e in entries {
        let newer = by
            .get(e.name.as_str())
            .is_none_or(|o| version_key(&e.version) > version_key(&o.version));
        if newer {
            by.insert(&e.name, e);
        }
    }
    by.into_values().collect()
}

/// `lee search [QUERY]`.
pub fn search(args: &[String]) -> Result<(), String> {
    let q = args.join(" ").to_lowercase();
    let entries = parse(&fetch()?);
    let hits: Vec<&Entry> = latest(&entries)
        .into_iter()
        .filter(|e| {
            q.is_empty()
                || e.name.to_lowercase().contains(&q)
                || e.description.to_lowercase().contains(&q)
        })
        .collect();
    if hits.is_empty() {
        println!("no package matches `{q}`");
    }
    let w = hits.iter().map(|e| e.name.len()).max().unwrap_or(0);
    for e in hits {
        println!("{:w$}  {:8}  {}", e.name, e.version, e.description);
    }
    Ok(())
}

/// The source of `lee add NAME [--version V]`: the package's git
/// repository at the tag of that version (the newest by default).
pub fn lookup(name: &str, version: Option<&str>) -> Result<project::Source, String> {
    let entries = parse(&fetch()?);
    let e = match version {
        Some(v) => entries
            .iter()
            .find(|e| e.name == name && e.version == v.trim_start_matches('v')),
        None => latest(&entries).into_iter().find(|e| e.name == name),
    };
    let e = e.ok_or_else(|| match version {
        Some(v) => format!("the registry has no `{name}` version {v}"),
        None => format!("the registry has no package `{name}` (see lee search)"),
    })?;
    Ok(project::Source::Git {
        url: e.git.clone(),
        spec: Some(("tag".into(), format!("v{}", e.version))),
    })
}

fn git(dir: &Path, args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(args)
        .output()
        .map_err(|e| format!("cannot run git: {e}"))?;
    if !o.status.success() {
        return Err(format!(
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
}

/// Runs `lee ARGS` in the project, for publish's checks.
fn lee_ok(root: &Path, args: &[&str]) -> Result<(), String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let o = Command::new(exe)
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|e| e.to_string())?;
    if o.status.success() {
        return Ok(());
    }
    Err(format!(
        "`lee {}` failed:\n{}{}",
        args.join(" "),
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    ))
}

/// `lee publish [--dry-run]`: checks the package, tags `vVERSION` and pushes
/// the tag, then adds the entry to a registry file, or prints it to submit
/// to the default registry.
pub fn publish(args: &[String]) -> Result<(), String> {
    let dry = match args {
        [] => false,
        [d] if d == "--dry-run" => true,
        _ => return Err("usage: lee publish [--dry-run]".into()),
    };
    let p: Project = project::find().ok_or("not in a project (no lee.toml)")??;
    let root = &p.root;
    if version_key(&p.version).is_none_or(|k| k.len() != 3) {
        return Err(format!("version `{}` in lee.toml is not X.Y.Z", p.version));
    }
    if p.description.is_empty() {
        return Err("add a `description = \"...\"` under [package] in lee.toml".into());
    }
    if let Some(d) = p
        .deps
        .iter()
        .find(|d| matches!(d.source, project::Source::Path(_)))
    {
        return Err(format!(
            "dependency `{}` is a path: a published package can depend only on git or registry packages",
            d.name
        ));
    }
    git(root, &["rev-parse", "--git-dir"])
        .map_err(|_| "the package must be a git repository".to_string())?;
    if !git(root, &["status", "--porcelain"])?.is_empty() {
        return Err("commit your changes first: the working tree is not clean".into());
    }
    let url = match &p.repository {
        Some(r) => r.clone(),
        None => git(root, &["remote", "get-url", "origin"])
            .map_err(|_| "no `repository` in lee.toml and no git remote `origin`".to_string())?,
    };
    let entry = Entry {
        name: p.name.clone(),
        version: p.version.clone(),
        git: url.clone(),
        description: p.description.clone(),
    };
    // The registry: the name must be free or ours, the version new.
    let src = source();
    let entries = parse(&fetch().or_else(|e| {
        if !is_url(&src) && !Path::new(&src).exists() {
            Ok(String::new())
        } else {
            Err(e)
        }
    })?);
    if let Some(o) = entries.iter().find(|e| e.name == p.name && e.git != url) {
        return Err(format!(
            "`{}` is already in the registry, from {}",
            p.name, o.git
        ));
    }
    if entries
        .iter()
        .any(|e| e.name == p.name && e.version == p.version)
    {
        return Err(format!(
            "{} {} is already published: raise `version` in lee.toml",
            p.name, p.version
        ));
    }
    eprintln!("checking {} {}", p.name, p.version);
    lee_ok(root, &["check"])?;
    if root.join("tests").is_dir() {
        lee_ok(root, &["test"])?;
    }
    let tag = format!("v{}", p.version);
    let head = git(root, &["rev-parse", "HEAD"])?;
    match git(root, &["rev-parse", &format!("{tag}^{{commit}}")]) {
        Ok(c) if c != head => {
            return Err(format!(
                "tag {tag} exists but is not the current commit: raise `version` in lee.toml"
            ))
        }
        Ok(_) => {}
        Err(_) if dry => eprintln!("would tag {tag}"),
        Err(_) => {
            git(root, &["tag", &tag])?;
            eprintln!("tagged {tag}");
        }
    }
    if dry {
        println!(
            "dry run: {} {} is ready to publish\n\n{}",
            p.name,
            p.version,
            entry.toml()
        );
        return Ok(());
    }
    if git(root, &["remote", "get-url", "origin"]).is_ok() {
        git(root, &["push", "origin", &tag])?;
        eprintln!("pushed {tag} to origin");
    } else {
        eprintln!("no git remote `origin`: push {tag} to {url} yourself");
    }
    if is_url(&src) {
        println!(
            "{} {} is tagged. To list it in the registry, add this to registry/index.toml ({SUBMIT}) in a pull request:\n\n{}",
            p.name,
            p.version,
            entry.toml()
        );
    } else {
        let path = PathBuf::from(&src);
        let mut text = std::fs::read_to_string(&path).unwrap_or_default();
        if !text.is_empty() && !text.ends_with("\n\n") {
            text.push('\n');
        }
        text.push_str(&entry.toml());
        std::fs::write(&path, text).map_err(|e| format!("cannot write {src}: {e}"))?;
        println!("published {} {} to {src}", p.name, p.version);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_and_latest() {
        let text = "# index\n[[package]]\nname = \"a\"\nversion = \"0.2.0\"\ngit = \"g\"\ndescription = \"say \\\"hi\\\"\"\n\n[[package]]\nname = \"a\"\nversion = \"0.10.0\"\ngit = \"g\"\n\n[[package]]\nname = \"bad\"\nversion = \"x\"\ngit = \"g\"\n";
        let es = parse(text);
        assert_eq!(es.len(), 2);
        assert_eq!(es[0].description, "say \"hi\"");
        assert_eq!(latest(&es)[0].version, "0.10.0");
        assert_eq!(parse(&es[0].toml()), vec![es[0].clone()]);
    }
}
