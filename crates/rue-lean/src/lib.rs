//! Reading Lean 4 `.olean` files, for importing Lean declarations into Rue.
//!
//! Nothing here is trusted: imported declarations are translated to `.core`
//! and rechecked by Rue's kernel (see doc/trust.md).

pub mod decl;
pub mod olean;
pub mod to_core;

pub use decl::{Decl, Expr, Kind, Level, Name, Reader};
pub use olean::{Olean, OleanError};

/// Opens a module with its full kernel environment. Since Lean 4.36 a
/// module's public `X.olean` states theorems as axioms; the proofs are in
/// `X.olean.private`, which (with the parts before it) is opened instead
/// when it exists.
pub fn open_module(path: impl AsRef<std::path::Path>) -> Result<Olean, OleanError> {
    let path = path.as_ref();
    let s = path.to_string_lossy();
    if s.ends_with(".olean") {
        let private = std::path::PathBuf::from(format!("{s}.private"));
        if private.exists() {
            return Olean::open(private);
        }
    }
    Olean::open(path)
}

/// The library directory of the installed Lean toolchain: `$LEAN_LIB`, else
/// `lean --print-libdir`.
pub fn lean_libdir() -> Option<std::path::PathBuf> {
    if let Ok(d) = std::env::var("LEAN_LIB") {
        return Some(d.into());
    }
    let out = std::process::Command::new("lean")
        .arg("--print-libdir")
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8(out.stdout).ok()?;
    Some(s.trim().into())
}
