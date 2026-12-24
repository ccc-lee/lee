//! The proof cache: the kernel terms of theorems elaborated before, so that
//! checking a file again skips their tactics. On by `LEE_CACHE_DIR` (the
//! `lee` command sets it to `~/.lee/cache`).
//!
//! An entry is keyed by the theorem's name and its source text, and holds
//! the theorem as `.core` text. It is only a hint: the statement is always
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

fn path(key: &str) -> Option<PathBuf> {
    dir().map(|d| d.join(&key[..2]).join(format!("{key}.core")))
}

/// The cached theorem, if any: a `Command::Theorem` named `full`.
pub fn load(key: &str, full: &str) -> Option<Command> {
    let p = path(key)?;
    let text = std::fs::read_to_string(&p).ok()?;
    // Used now: `lee cache prune` removes what has not been used for long.
    if let Ok(f) = std::fs::File::options().append(true).open(&p) {
        let _ = f.set_modified(std::time::SystemTime::now());
    }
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

/// Stores `.core` text for the key; written to a temporary file and
/// renamed, so a reader never sees half an entry. Errors are ignored: the
/// cache is an optimization.
pub fn store(key: &str, core: &str) {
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
