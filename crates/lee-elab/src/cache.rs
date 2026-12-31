//! The proof cache: the kernel terms of theorems elaborated before, so that
//! checking a file again skips their tactics. On by `LEE_CACHE_DIR` (the
//! `lee` command sets it to `~/.lee/cache`).
//!
//! An entry is keyed by the theorem's name and its source text, and holds
//! the theorem in the binary form of `cache_bin` (older entries: `.core`
//! text, still read). It is only a hint: the statement is always
//! elaborated afresh and must print the same as the entry's, and the
//! kernel checks the proof as it checks every other; when either fails the
//! proof is elaborated as if there were no entry. So a stale or corrupt
//! entry costs time, never soundness.

use lee_core::syntax::Command;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

pub static HITS: AtomicUsize = AtomicUsize::new(0);
pub static STORED: AtomicUsize = AtomicUsize::new(0);

pub fn dir() -> Option<PathBuf> {
    match std::env::var_os("LEE_CACHE_DIR") {
        Some(d) if !d.is_empty() => Some(PathBuf::from(d).join("proofs")),
        _ => None,
    }
}

/// The key of a theorem: its full name and source text, with the version
/// (another version may elaborate differently).
pub fn key(full: &str, text: &str) -> String {
    let mut data = Vec::new();
    for part in [env!("CARGO_PKG_VERSION"), full, text] {
        data.extend_from_slice(part.as_bytes());
        data.push(0);
    }
    lee_core::sha256::hex(&lee_core::sha256::sha256(&data))
}

/// A hex SHA-256 of `text`.
pub fn digest(text: &str) -> String {
    lee_core::sha256::hex(&lee_core::sha256::sha256(text.as_bytes()))
}

fn path(key: &str) -> Option<PathBuf> {
    dir().map(|d| d.join(&key[..2]).join(format!("{key}.core")))
}

/// The cached theorem, if any: a `Command::Theorem` named `full`.
pub fn load(key: &str, full: &str) -> Option<Command> {
    let bytes = read(key)?;
    if bytes.starts_with(crate::cache_bin::MAGIC) {
        let mut es = crate::cache_bin::decode(&bytes)?;
        if es.len() != 1 {
            return None;
        }
        let e = es.pop()?;
        if !e.theorem || &*e.name != full || e.runtime.is_some() {
            return None;
        }
        return Some(Command::Theorem {
            name: e.name,
            lparams: e.lparams,
            ty: e.ty,
            value: e.value,
            unfold: e.unfold,
        });
    }
    let text = String::from_utf8(bytes).ok()?;
    let mut cmds = lee_core::syntax::parse_file(&text).ok()?;
    if cmds.len() != 1 {
        return None;
    }
    let c = cmds.pop()?;
    match &c {
        Command::Theorem { name, .. } if &**name == full => Some(c),
        _ => None,
    }
}

/// An entry's bytes, marking it used (`lee cache prune` removes what has
/// not been used for long): one open, and the time is set only when it is
/// more than a day old (a hit costs a few system calls, and imports make
/// thousands).
fn read(key: &str) -> Option<Vec<u8>> {
    use std::io::Read;
    let p = path(key)?;
    let mut f = std::fs::File::open(&p).ok()?;
    let mut bytes = Vec::new();
    f.read_to_end(&mut bytes).ok()?;
    let now = std::time::SystemTime::now();
    let stale = f
        .metadata()
        .and_then(|m| m.modified())
        .map(|t| {
            now.duration_since(t)
                .map_or(false, |d| d.as_secs() > 86_400)
        })
        .unwrap_or(false);
    if stale {
        let _ = f.set_modified(now);
    }
    Some(bytes)
}

/// Stores a checked theorem (binary form; see `cache_bin`).
pub fn store_theorem(key: &str, d: &lee_core::Decl) {
    let lee_core::DeclKind::Theorem { value, unfold } = &d.kind else {
        return;
    };
    let e = crate::cache_bin::Entry {
        name: d.name.clone(),
        theorem: true,
        lparams: d.lparams.clone(),
        ty: d.ty.clone(),
        value: value.clone(),
        runtime: None,
        unfold: unfold.clone(),
    };
    if let Some(b) = crate::cache_bin::encode(&[e]) {
        store(key, &b);
    }
}

/// Stores `.core` text for the key; written to a temporary file and
/// renamed, so a reader never sees half an entry. Errors are ignored: the
/// cache is an optimization.
pub fn store(key: &str, core: &[u8]) {
    let Some(p) = path(key) else {
        return;
    };
    let Some(parent) = p.parent() else {
        return;
    };
    if std::fs::create_dir_all(parent).is_err() {
        return;
    }
    let tmp = parent.join(format!(".{key}.{}", std::process::id()));
    if std::fs::write(&tmp, core).is_ok() && std::fs::rename(&tmp, &p).is_ok() {
        STORED.fetch_add(1, Ordering::Relaxed);
    } else {
        let _ = std::fs::remove_file(&tmp);
    }
}

/// The runtime body's name in a definition entry.
fn rt_name(full: &str) -> String {
    format!("{full}._cached_runtime")
}

/// Stores a definition's elaborated type and value, its runtime body if
/// any, and the definitions its tactics unfolded.
pub fn store_def(
    key: &str,
    full: &str,
    lparams: &[lee_core::Name],
    ty: &lee_core::Expr,
    value: &lee_core::Expr,
    runtime: Option<&lee_core::Expr>,
    unfold: &[lee_core::Name],
) {
    let e = crate::cache_bin::Entry {
        name: full.into(),
        theorem: false,
        lparams: lparams.to_vec(),
        ty: ty.clone(),
        value: value.clone(),
        runtime: runtime.cloned(),
        unfold: unfold.to_vec(),
    };
    // Only an entry that reads back.
    if let Some(b) = crate::cache_bin::encode(&[e]) {
        if crate::cache_bin::decode(&b).is_some() {
            store(key, &b);
        }
    }
}

type DefEntry = (
    Vec<lee_core::Name>,
    lee_core::Expr,
    lee_core::Expr,
    Option<lee_core::Expr>,
    Vec<lee_core::Name>,
);

fn load_text(text: &str, full: &str) -> Option<DefEntry> {
    let cmds = lee_core::syntax::parse_file(text).ok()?;
    let mut it = cmds.into_iter();
    let Some(Command::Def {
        name,
        lparams,
        ty,
        value,
        unfold,
        ..
    }) = it.next()
    else {
        return None;
    };
    if &*name != full {
        return None;
    }
    let rt = match it.next() {
        None => None,
        Some(Command::Def { name, value, .. }) if *name == *rt_name(full) => Some(value),
        Some(_) => return None,
    };
    if it.next().is_some() {
        return None;
    }
    Some((lparams, ty, value, rt, unfold))
}

/// A cached definition, if any (as `store_def` wrote it).
pub fn load_def(key: &str, full: &str) -> Option<DefEntry> {
    let bytes = read(key)?;
    if bytes.starts_with(crate::cache_bin::MAGIC) {
        let mut es = crate::cache_bin::decode(&bytes)?;
        if es.len() != 1 {
            return None;
        }
        let e = es.pop()?;
        if e.theorem || &*e.name != full {
            return None;
        }
        return Some((e.lparams, e.ty, e.value, e.runtime, e.unfold));
    }
    load_text(&String::from_utf8(bytes).ok()?, full)
}
