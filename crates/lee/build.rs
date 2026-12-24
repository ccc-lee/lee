//! Embeds `dist/` (the standard library, the backend and the C runtime)
//! into the `lee` executable, so that an installed `lee` needs no checkout
//! of the repository: `toolchain.rs` unpacks it into `~/.lee`. Symbolic
//! links are skipped (`dist/lib/core` is `lee-elab`'s, embedded there).

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", dir.display()))
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for p in entries {
        let meta = std::fs::symlink_metadata(&p).unwrap();
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            walk(&p, out);
        } else {
            out.push(p);
        }
    }
}

fn main() {
    // `lee self update` downloads the release built for this target.
    println!(
        "cargo:rustc-env=LEE_TARGET={}",
        std::env::var("TARGET").unwrap_or_default()
    );
    let root = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap()).join("dist");
    println!("cargo:rerun-if-changed={}", root.display());
    let mut files = Vec::new();
    walk(&root, &mut files);
    // FNV-1a over names and contents: the toolchain directory's suffix,
    // so that a changed library is unpacked afresh.
    let mut h: u64 = 0xcbf29ce484222325;
    let mut src = String::from("pub static FILES: &[(&str, &[u8])] = &[\n");
    for f in &files {
        println!("cargo:rerun-if-changed={}", f.display());
        let rel = f
            .strip_prefix(&root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        for b in rel.bytes().chain(std::fs::read(f).unwrap()) {
            h ^= b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        writeln!(
            src,
            "    ({rel:?}, include_bytes!({:?})),",
            f.display().to_string()
        )
        .unwrap();
    }
    src.push_str("];\n");
    writeln!(src, "pub const HASH: &str = \"{h:016x}\";").unwrap();
    let out = PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("embedded.rs");
    std::fs::write(out, src).unwrap();
}
