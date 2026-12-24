//! Where `lee` finds the standard library, the backend and the C runtime
//! (its home): `LEE_HOME` when set; else the repository the executable was
//! built in (a development build); else the files embedded in the
//! executable (`build.rs`), unpacked once into
//! `~/.lee/toolchains/VERSION-HASH/` (`LEE_DATA_DIR` instead of `~/.lee`).
//! The home's `lib/` is appended to the module search path `LEE_PATH`.

use std::path::{Path, PathBuf};
use std::sync::OnceLock;

mod embedded {
    include!(concat!(env!("OUT_DIR"), "/embedded.rs"));
}

/// How the home was found.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Source {
    Env,
    Repo,
    Embedded,
}

impl Source {
    pub fn describe(self) -> &'static str {
        match self {
            Source::Env => "LEE_HOME",
            Source::Repo => "the repository lee was built in",
            Source::Embedded => "unpacked from the lee executable",
        }
    }
}

static HOME: OnceLock<Result<(PathBuf, Source), String>> = OnceLock::new();

fn is_home(d: &Path) -> bool {
    d.join("runtime/lee.h").is_file() && d.join("compiler/back/Back.lee").is_file()
}

/// `~/.lee`, or `LEE_DATA_DIR`.
pub fn data_dir() -> Option<PathBuf> {
    if let Some(d) = std::env::var_os("LEE_DATA_DIR") {
        return Some(PathBuf::from(d));
    }
    std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".lee"))
}

/// The directory the embedded files go to.
pub fn toolchain_dir() -> Option<PathBuf> {
    data_dir().map(|d| {
        d.join("toolchains")
            .join(format!("{}-{}", env!("CARGO_PKG_VERSION"), embedded::HASH))
    })
}

/// Unpacks the embedded files unless they are there already. Writes into
/// a fresh directory and renames it, so a half-written toolchain is never
/// used.
fn unpack() -> Result<PathBuf, String> {
    let dir = toolchain_dir().ok_or("cannot find a home directory: set HOME or LEE_DATA_DIR")?;
    if dir.join(".complete").is_file() {
        return Ok(dir);
    }
    let parent = dir.parent().unwrap();
    let tmp = parent.join(format!(".unpack-{}", std::process::id()));
    let fail = |what: &Path, e: std::io::Error| format!("cannot write {}: {e}", what.display());
    let _ = std::fs::remove_dir_all(&tmp);
    for (rel, bytes) in embedded::FILES {
        let p = tmp.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).map_err(|e| fail(&p, e))?;
        std::fs::write(&p, bytes).map_err(|e| fail(&p, e))?;
    }
    std::fs::write(tmp.join(".complete"), "").map_err(|e| fail(&tmp, e))?;
    if std::fs::rename(&tmp, &dir).is_err() {
        // Another `lee` got there first, or an incomplete directory is in
        // the way.
        let _ = std::fs::remove_dir_all(&tmp);
        if !dir.join(".complete").is_file() {
            return Err(format!(
                "cannot unpack the toolchain into {}",
                dir.display()
            ));
        }
    }
    Ok(dir)
}

fn find() -> Result<(PathBuf, Source), String> {
    if let Some(h) = std::env::var_os("LEE_HOME") {
        return Ok((PathBuf::from(h), Source::Env));
    }
    let exe = std::env::current_exe()
        .ok()
        .and_then(|e| e.canonicalize().ok());
    if let Some(d) = exe
        .as_deref()
        .and_then(|e| e.ancestors().find(|d| is_home(d)))
    {
        return Ok((d.to_path_buf(), Source::Repo));
    }
    unpack().map(|d| (d, Source::Embedded))
}

/// The home, found (and unpacked) on first use.
pub fn home() -> Result<&'static (PathBuf, Source), &'static String> {
    HOME.get_or_init(find).as_ref()
}

/// The proof cache (`lee_elab::cache`): `~/.lee/cache`, unless
/// `LEE_CACHE_DIR` is set (empty turns it off).
pub fn cache_dir() -> Option<PathBuf> {
    match std::env::var_os("LEE_CACHE_DIR") {
        Some(d) if d.is_empty() => None,
        Some(d) => Some(PathBuf::from(d)),
        None => data_dir().map(|d| d.join("cache")),
    }
}

/// Appends the home's `lib/` to `LEE_PATH` and turns the proof cache on.
/// Called before any thread starts.
pub fn setup_path() {
    if std::env::var_os("LEE_CACHE_DIR").is_none() {
        if let Some(d) = cache_dir() {
            std::env::set_var("LEE_CACHE_DIR", d);
        }
    }
    let mut parts: Vec<String> = std::env::var("LEE_PATH")
        .map(|p| {
            p.split(':')
                .filter(|s| !s.is_empty())
                .map(String::from)
                .collect()
        })
        .unwrap_or_default();
    let mut add = |d: PathBuf| {
        let d = d.to_string_lossy().into_owned();
        if !parts.contains(&d) {
            parts.push(d);
        }
    };
    // In a project: the directory of its main file, so that tests and
    // examples import the project's modules.
    if let Some(Ok(p)) = crate::project::find() {
        let main = PathBuf::from(p.main_file());
        if let Some(src) = main.parent() {
            add(src.canonicalize().unwrap_or(src.to_path_buf()));
        }
    }
    if let Ok((h, _)) = home() {
        add(h.join("lib"));
    }
    std::env::set_var("LEE_PATH", parts.join(":"));
}
