//! `lee`: the Lee command: projects, checking, running, building.

mod alloc;
mod deps;
mod doc;
mod fmt;
mod lsp;
mod mainthread;
mod project;
mod registry;
mod selfupdate;
mod test;
mod toolchain;

#[global_allocator]
static GLOBAL: alloc::LeeAlloc = alloc::LeeAlloc;

use std::io::Write;
use std::process::ExitCode;

const USAGE: &str = "\
usage: lee <command> [options] [FILE]

Without FILE, check, run, build, dump and report work on the project
around the current directory (its lee.toml): its main file, and for build
the executable build/NAME.

projects:
  new [--lib] NAME           create the project NAME in a new directory
                             (--lib: a library, src/Lib.lee, no main)
  init [--lib] [NAME]        create a project in the current directory
  add NAME [--version V]     depend on a registry package (its git tag)
  add NAME --path DIR        depend on a project: `import NAME` (its main
  add NAME --git URL [--tag T | --rev R | --branch B]
                             file), `import NAME.Module`; git commits are
                             kept in lee.lock
  remove NAME                drop a dependency
  search [QUERY]             list registry packages matching QUERY
  publish [--dry-run]        check the package, tag vVERSION and push it,
                             and list it in the registry (LEE_REGISTRY)
  update [NAME...]           move git dependencies to their newest commit
  tree                       print the dependencies

commands:
  check [--json] FILE        elaborate and kernel-check a file
  dump --core [--all] FILE   print the checked declarations as .core text
                             (--all: with the Lee prelude, for lee-check)
  dump --ir FILE             print the erased program reachable from `main`
  run FILE [ARGS...]         check and run a file on the VM; in a project,
                             `lee run -- ARGS...`
  run -O FILE [ARGS]         compile natively (as build, into the cache) and
                             run that: much faster than the VM; only `main`
  build [-o OUT] FILE        compile a file to an executable: the Lee backend
                             (compiler/back) turns `dump --ir` into C, then cc
  build --target riscv64 FILE  cross-compile for bare RISC-V 64 with
                             riscv64-unknown-elf-gcc (or $LEE_TARGET_CC);
                             run it with `spike pk OUT`
  build --target riscv64-virt FILE  the same, bare metal on QEMU `virt`
                             and freestanding (no newlib: Lee's own small
                             C library): qemu-system-riscv64 -machine virt
                             -bios none -m 512M -nographic -kernel OUT
  check --all-errors FILE    go on after an error: report every failed declaration
  run --no-eval FILE         run `main` only, without the `#eval` commands
  run --eval-from LINE FILE  run only the `#eval`s from line LINE on, and `main` if it
                             is defined there; earlier declarations are checked and
                             usable (notebooks)
  run --eval-last FILE       run only the last `#eval`, and `main` if defined after it
  --ffi PATH                 (run, build) C code for `@[extern_c]` functions:
                             a .c file (compiled for `run`), or for `run` a
                             shared library, for `build` anything cc links
  report [--json] FILE       list what the file takes on trust beyond the
                             kernel: axioms (smt's too), @[trusted] and
                             @[unsafe] definitions, primitives, C functions
  lsp                        a language server on stdin/stdout: diagnostics
                             when a file is opened or saved
  test [-j N] [FILTER] [PATH...]  run the project's tests/ (or the files
                             and directories given): each file must run
                             and print its `-- expect: TEXT` lines, or
                             fail with its `-- error: TEXT` lines
  doc [--open] [-o DIR] [FILE]  HTML documentation of the project (or the
                             file): declarations, types and /-- -/
                             comments, in build/doc/
  fmt [--check] [PATH...]    format the project's src/ and tests/ (or the
                             files given): spacing and blank lines only,
                             never indentation; --check lists what would
                             change and exits 1
  clean [--cache]            remove the project's build/ (--cache: and the
                             proof cache, ~/.lee/cache)
  cache stats                the proof cache: entries, size, oldest use
  cache prune [--days N]     remove proofs not used for N days (30)
  env                        print where lee finds its library and runtime
  self update [--check]      replace lee with the latest release (not
                             for `cargo install`: run that again)
  help                       print this help
  version                    print the version

exit codes: 0 ok, 1 the file has errors, 2 usage or unreadable file";

struct Opts {
    json: bool,
    core: bool,
    ir: bool,
    all: bool,
    no_eval: bool,
    /// `--eval-from LINE`: only the `#eval`s at or after this line.
    eval_from: Option<u32>,
    /// `--eval-last`: only the last `#eval`.
    eval_last: bool,
    /// `--all-errors`: go on after a failed declaration, report every error.
    all_errors: bool,
    out: Option<String>,
    files: Vec<String>,
    /// `--ffi PATH`: C code for `@[extern_c]` functions.
    ffi: Vec<String>,
    /// `--target riscv64`: build for bare RISC-V 64 (newlib).
    target: Option<String>,
    /// Without a file: the project's executable, the default of `-o`.
    project_out: Option<String>,
    /// `lee build`'s own backend: the project's `[ffi]` is not for it.
    backend: bool,
    /// `lee run -O`: compile natively (as `lee build`) and run that.
    native: bool,
}

fn parse_opts(args: &[String]) -> Result<Opts, String> {
    let mut o = Opts {
        json: false,
        core: false,
        ir: false,
        all: false,
        no_eval: false,
        eval_from: None,
        eval_last: false,
        all_errors: false,
        out: None,
        files: vec![],
        ffi: vec![],
        target: None,
        project_out: None,
        backend: false,
        native: false,
    };
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--no-eval" => o.no_eval = true,
            "--eval-last" => o.eval_last = true,
            "--all-errors" => o.all_errors = true,
            "-O" => o.native = true,
            "--eval-from" => {
                let n = it.next().ok_or("`--eval-from` needs a line number")?;
                o.eval_from = Some(
                    n.parse()
                        .map_err(|_| format!("`--eval-from`: `{n}` is not a line number"))?,
                );
            }
            "-o" => o.out = Some(it.next().ok_or("`-o` needs a file")?.clone()),
            "--json" => o.json = true,
            "--ffi" => o.ffi.push(it.next().ok_or("`--ffi` needs a file")?.clone()),
            "--target" => {
                let t = it.next().ok_or("`--target` needs a target")?;
                if t != "riscv64" && t != "riscv64-virt" {
                    return Err(format!(
                        "unknown target `{t}` (known: riscv64, riscv64-virt)"
                    ));
                }
                o.target = Some(t.clone());
            }
            "--core" => o.core = true,
            "--ir" => o.ir = true,
            "--all" => o.all = true,
            s if s.starts_with('-') => return Err(format!("unknown option `{s}`")),
            s => o.files.push(s.to_string()),
        }
    }
    if o.files.is_empty() {
        match project::find() {
            Some(Ok(p)) => {
                o.files.push(p.main_file());
                o.project_out = Some(p.out());
            }
            Some(Err(e)) => return Err(e),
            None => {
                return Err(format!(
                    "expected a file, or a project ({} here or above; see `lee new`)",
                    project::MANIFEST
                ))
            }
        }
    }
    if o.files.len() != 1 {
        return Err("expected one file".into());
    }
    Ok(o)
}

/// Elaborates the file; prints diagnostics. `None` on error.
fn elaborate(o: &Opts) -> Result<lee_elab::Elaborator, ExitCode> {
    let file = &o.files[0];
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("lee: cannot read {file}: {e}");
            return Err(ExitCode::from(2));
        }
    };
    let mut el = lee_elab::Elaborator::new();
    if o.all_errors {
        // Every declaration, each failed one reported (leemath #40).
        let ds = el.elab_file_all(file, &src);
        if !ds.is_empty() {
            for d in &ds {
                if o.json {
                    eprintln!("{}", d.to_json());
                } else {
                    eprint!("{}", render(d));
                }
            }
            if !o.json {
                eprintln!("{} error{}", ds.len(), if ds.len() == 1 { "" } else { "s" });
            }
            return Err(ExitCode::from(1));
        }
        for m in &el.st.messages {
            if o.core || o.ir {
                eprintln!("{m}");
            } else {
                println!("{m}");
            }
        }
        return Ok(el);
    }
    match el.elab_file(file, &src) {
        Ok(()) => {
            for m in &el.st.messages {
                // `lee dump` keeps stdout for the dump.
                if o.core || o.ir {
                    eprintln!("{m}");
                } else {
                    println!("{m}");
                }
            }
            Ok(el)
        }
        Err(d) => {
            if o.json {
                eprintln!("{}", d.to_json());
            } else {
                eprint!("{}", render(&d));
            }
            Err(ExitCode::from(1))
        }
    }
}

/// A diagnostic as `file:line:col: error: FIRST LINE`, the source line
/// with the place underlined, then the rest of the message. In color when
/// stderr is a terminal (and `NO_COLOR` is not set).
fn render(d: &lee_elab::Diagnostic) -> String {
    // An error in an imported module: `in module `M`: FILE:L:C: error: MSG`;
    // shown at its own place, with the chain of imports after it.
    if let Some(rest) = d.msg.strip_prefix("in module `") {
        if let Some((m, inner)) = rest.split_once("`: ") {
            if let Some((loc, msg)) = inner.split_once(": error: ") {
                let mut parts = loc.rsplitn(3, ':');
                let (c, l, f) = (parts.next(), parts.next(), parts.next());
                if let (Some(c), Some(l), Some(f)) = (c, l, f) {
                    if let (Ok(line), Ok(col)) = (l.parse(), c.parse()) {
                        let inner = lee_elab::Diagnostic {
                            file: f.to_string(),
                            pos: lee_syntax::lexer::Pos { line, col },
                            msg: msg.to_string(),
                        };
                        return format!(
                            "{}note: imported as `{m}` by {}:{}:{}\n",
                            render(&inner),
                            d.file,
                            d.pos.line,
                            d.pos.col
                        );
                    }
                }
            }
        }
    }
    use std::io::IsTerminal;
    let color = std::io::stderr().is_terminal() && std::env::var_os("NO_COLOR").is_none();
    let paint = |code: &str, s: &str| {
        if color {
            format!("\x1b[{code}m{s}\x1b[0m")
        } else {
            s.to_string()
        }
    };
    let mut lines = d.msg.lines();
    let first = lines.next().unwrap_or("");
    let mut out = format!(
        "{}: {} {}\n",
        paint("1", &format!("{}:{}:{}", d.file, d.pos.line, d.pos.col)),
        paint("1;31", "error:"),
        paint("1", first)
    );
    let src_line = std::fs::read_to_string(&d.file).ok().and_then(|src| {
        src.lines()
            .nth((d.pos.line as usize).checked_sub(1)?)
            .map(String::from)
    });
    if let Some(text) = src_line {
        let n = d.pos.line.to_string();
        let pad = " ".repeat(n.len());
        let chars: Vec<char> = text.chars().collect();
        let col = (d.pos.col as usize).saturating_sub(1).min(chars.len());
        // Underline the token there: up to a space or a bracket.
        let len = chars[col..]
            .iter()
            .take_while(|c| !c.is_whitespace() && !"()[]{},".contains(**c))
            .count()
            .max(1);
        let lead: String = chars[..col]
            .iter()
            .map(|c| if *c == '\t' { '\t' } else { ' ' })
            .collect();
        let bar = paint("1;34", "|");
        out.push_str(&format!("{pad} {bar}\n"));
        out.push_str(&format!("{} {bar} {text}\n", paint("1;34", &n)));
        out.push_str(&format!(
            "{pad} {bar} {lead}{}\n",
            paint("1;31", &"^".repeat(len))
        ));
    }
    for l in lines {
        out.push_str(l);
        out.push('\n');
    }
    out
}

/// The erased program reachable from `main`.
fn dump_ir(el: &lee_elab::Elaborator) -> ExitCode {
    let defs: std::collections::HashMap<_, _> = el
        .st
        .runtime
        .iter()
        .map(|(n, d)| (n.clone(), (d.lparams.clone(), d.value.clone())))
        .collect();
    let src = lee_vm::Source {
        env: el.env(),
        defs: &defs,
        externs: &el.st.externs,
        inline: &el.st.macro_inline,
    };
    match lee_vm::export::export(&src, &["main".into()]) {
        Ok(t) => {
            print!("{t}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("lee dump --ir: {e}");
            ExitCode::from(1)
        }
    }
}

/// The directory with `runtime/` and `compiler/` (see `toolchain`).
fn lee_home() -> Option<std::path::PathBuf> {
    match toolchain::home() {
        Ok((h, _)) => Some(h.clone()),
        Err(e) => {
            eprintln!("lee: {e}");
            None
        }
    }
}

fn mtime(p: &std::path::Path) -> Option<std::time::SystemTime> {
    std::fs::metadata(p).and_then(|m| m.modified()).ok()
}

/// The native backend, `target/lee-back` under the Lee home: built with the
/// VM-hosted backend when missing or older than its sources or `lee`.
fn native_backend(home: &std::path::Path) -> Result<std::path::PathBuf, ExitCode> {
    let exe = home.join("target/lee-back");
    let src = home.join("compiler/back/Back.lee");
    let deps = [
        src.clone(),
        home.join("compiler/back/Ir.lee"),
        home.join("runtime/lee.c"),
        home.join("runtime/lee.h"),
        std::env::current_exe().unwrap_or_default(),
    ];
    let fresh = match mtime(&exe) {
        Some(t) => deps.iter().all(|d| mtime(d).is_some_and(|m| m <= t)),
        None => false,
    };
    if fresh {
        return Ok(exe);
    }
    eprintln!("lee build: building the native backend (once per Lee version)…");
    let _ = std::fs::create_dir_all(home.join("target"));
    // Build beside the final name, then rename, so that concurrent builds
    // never see a partial executable.
    let tmp = home.join(format!("target/lee-back.{}", std::process::id()));
    let o = Opts {
        json: false,
        core: false,
        ir: false,
        all: false,
        no_eval: false,
        eval_from: None,
        eval_last: false,
        all_errors: false,
        out: Some(tmp.to_string_lossy().into_owned()),
        files: vec![src.to_string_lossy().into_owned()],
        ffi: vec![],
        target: None,
        project_out: None,
        backend: true,
        native: false,
    };
    let c = build_with(&o, home, None);
    if c != ExitCode::SUCCESS {
        return Err(c);
    }
    if let Err(e) = std::fs::rename(&tmp, &exe) {
        eprintln!("lee build: cannot install {}: {e}", exe.display());
        return Err(ExitCode::from(2));
    }
    for ext in ["ir", "c"] {
        let _ = std::fs::remove_file(format!("{}.{ext}", tmp.display()));
    }
    Ok(exe)
}

/// `lee build`: the IR goes to `OUT.ir`, the backend writes `OUT.c`, and
/// cc links it with the runtime. The backend is the native `lee-back`
/// unless `LEE_VM_BACKEND` is set.
fn build(o: &Opts) -> ExitCode {
    let Some(home) = lee_home() else {
        eprintln!("lee build: cannot find the Lee runtime (see `lee env`); set LEE_HOME");
        return ExitCode::from(2);
    };
    let back = if std::env::var("LEE_VM_BACKEND").is_ok() {
        None
    } else {
        match native_backend(&home) {
            Ok(b) => Some(b),
            Err(c) => return c,
        }
    };
    build_with(o, &home, back.as_deref())
}

fn build_with(o: &Opts, home: &std::path::Path, back: Option<&std::path::Path>) -> ExitCode {
    let el = match elaborate(o) {
        Ok(el) => el,
        Err(c) => return c,
    };
    let file = std::path::Path::new(&o.files[0]);
    let out = o
        .out
        .clone()
        .or_else(|| o.project_out.clone())
        .unwrap_or_else(|| file.with_extension("").to_string_lossy().into_owned());
    if let Some(dir) = std::path::Path::new(&out).parent() {
        if !dir.as_os_str().is_empty() {
            let _ = std::fs::create_dir_all(dir);
        }
    }
    let (ir_path, c_path) = (format!("{out}.ir"), format!("{out}.c"));
    let defs: std::collections::HashMap<_, _> = el
        .st
        .runtime
        .iter()
        .map(|(n, d)| (n.clone(), (d.lparams.clone(), d.value.clone())))
        .collect();
    let src = lee_vm::Source {
        env: el.env(),
        defs: &defs,
        externs: &el.st.externs,
        inline: &el.st.macro_inline,
    };
    // `main : IO Unit`, `IO UInt32`, or either after `List String →`.
    let shape = match el.env().get("main").map(|d| main_shape(&d.ty)) {
        Some(Ok(s)) => s,
        Some(Err(t)) => {
            eprintln!(
                "lee build: `main` has type `{t}`; it must be `IO Unit`, `IO UInt32`, \
                 `List String → IO Unit` or `List String → IO UInt32`"
            );
            return ExitCode::from(1);
        }
        None => (false, false),
    };
    let mut roots: Vec<lee_core::Name> = vec!["main".into()];
    roots.extend(el.st.exports.iter().map(|e| e.1.as_str().into()));
    let ir = match lee_vm::export::export(&src, &roots) {
        Ok(mut t) => {
            t.push_str(&format!(
                "(main-shape {} {})\n",
                shape.0 as u8, shape.1 as u8
            ));
            // `@[export_c]`: the C symbol, the function it runs, its arity.
            for (sym, f, n, codes) in &el.st.exports {
                t.push_str(&format!("(export \"{sym}\" \"{f}\" {n} \"{codes}\")\n"));
            }
            t
        }
        Err(e) => {
            eprintln!("lee build: {e}");
            return ExitCode::from(1);
        }
    };
    if let Err(e) = std::fs::write(&ir_path, ir) {
        eprintln!("lee build: cannot write {ir_path}: {e}");
        return ExitCode::from(2);
    }
    let ok = match back {
        Some(exe) => std::process::Command::new(exe)
            .args([&ir_path, &c_path])
            .status()
            .is_ok_and(|s| s.success()),
        None => {
            // The backend on the VM.
            let back = Opts {
                json: false,
                core: false,
                ir: false,
                all: false,
                no_eval: true,
                eval_from: None,
                eval_last: false,
                all_errors: false,
                out: None,
                ffi: vec![],
                target: None,
                project_out: None,
                backend: true,
                native: false,
                files: vec![home
                    .join("compiler/back/Back.lee")
                    .to_string_lossy()
                    .into_owned()],
            };
            run(&back, vec![ir_path.clone(), c_path.clone()]) == ExitCode::SUCCESS
        }
    };
    if !ok {
        eprintln!("lee build: the backend failed on {ir_path}");
        return ExitCode::from(1);
    }
    let rt = home.join("runtime");
    // `--target riscv64` builds with a bare-metal cross compiler (newlib,
    // run it with `spike pk`): no threads, so the runtime runs `main` on
    // the main stack.
    let bare = o.target.is_some();
    // `riscv64-virt`: bare metal on QEMU `virt` (machine mode, no proxy
    // kernel), freestanding: our start code, machine glue, memory map and
    // C library (runtime/virt/libc.c and include/), no newlib; libgcc
    // only for the compiler's helpers (128-bit integers, quad floats).
    let is_virt = o.target.as_deref() == Some("riscv64-virt");
    let virt: Vec<std::ffi::OsString> = if is_virt {
        let v = rt.join("virt");
        let cc =
            std::env::var("LEE_TARGET_CC").unwrap_or_else(|_| "riscv64-unknown-elf-gcc".into());
        let gcc_inc = std::process::Command::new(&cc)
            .arg("-print-file-name=include")
            .output()
            .ok()
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .unwrap_or_default();
        vec![
            "-mcmodel=medany".into(),
            "-ffreestanding".into(),
            "-nostdinc".into(),
            "-isystem".into(),
            v.join("include").into(),
            "-isystem".into(),
            gcc_inc.into(),
            "-nostartfiles".into(),
            "-nostdlib".into(),
            "-Wl,--no-warn-rwx-segments".into(),
            "-T".into(),
            v.join("link.ld").into(),
            v.join("crt.S").into(),
            v.join("trap.S").into(),
            v.join("setjmp.S").into(),
            v.join("sys.c").into(),
            v.join("libc.c").into(),
            "-lgcc".into(),
        ]
    } else {
        vec![]
    };
    let cc = if bare {
        std::env::var("LEE_TARGET_CC").unwrap_or_else(|_| "riscv64-unknown-elf-gcc".into())
    } else {
        std::env::var("CC").unwrap_or_else(|_| "cc".into())
    };
    let status = std::process::Command::new(&cc)
        .args(["-std=gnu11", "-O2", "-w", "-I"])
        .arg(&rt)
        // Link-time optimization lets the runtime's allocation and
        // reference counting inline into the program (about 10%).
        .args(if bare {
            &["-DLEE_NO_THREADS"][..]
        } else {
            &["-flto"]
        })
        .arg(&c_path)
        .arg(if bare {
            rt.join("lee.c")
        } else {
            runtime_object(&cc, &rt)
        })
        .args(&o.ffi)
        .args(if o.backend { vec![] } else { deps::ffi_build() })
        .args(&virt)
        .args(["-o", &out])
        .args(if is_virt {
            &[][..]
        } else if bare {
            &["-lm"][..]
        } else {
            &["-lpthread", "-lm"]
        })
        .status();
    match status {
        Ok(s) if s.success() => ExitCode::SUCCESS,
        Ok(_) => {
            eprintln!("lee build: {cc} failed on {c_path}");
            ExitCode::from(1)
        }
        Err(e) => {
            eprintln!("lee build: cannot run {cc}: {e}");
            ExitCode::from(2)
        }
    }
}

/// Runs the `#eval` commands in order, then `main` if there is one.
/// The shared libraries for `run --ffi`: `.c` files are compiled first.
fn ffi_libs(o: &Opts) -> Result<Vec<String>, String> {
    let mut libs = Vec::new();
    // Its `lee_platform_main` would end the process with the backend's run.
    if o.backend {
        return Ok(libs);
    }
    let all: Vec<String> = o.ffi.iter().cloned().chain(deps::ffi_run()).collect();
    // Entries starting with `-` (`-lsqlite3`, `-L…`, `-framework X`) are
    // flags for compiling the `.c` files into shared libraries (leedb #2).
    let mut flags: Vec<String> = Vec::new();
    let mut it = all.iter().peekable();
    while let Some(f) = it.next() {
        if f.starts_with('-') {
            flags.push(f.clone());
            // `-framework X` is two words.
            if f == "-framework" {
                if let Some(x) = it.next() {
                    flags.push(x.clone());
                }
            }
        }
    }
    // C files may call Lee functions back (`lee_callback`): they link
    // against a small shim that forwards to the VM.
    let ext = if cfg!(target_os = "macos") {
        "dylib"
    } else {
        "so"
    };
    let mut shim: Option<std::path::PathBuf> = None;
    if all.iter().any(|f| f.ends_with(".c")) {
        let dir = std::env::temp_dir();
        let src = dir.join(format!("lee-ffi-{}-shim.c", std::process::id()));
        let lib = dir.join(format!("lee-ffi-{}-shim.{ext}", std::process::id()));
        let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
        let ok = std::fs::write(&src, lee_vm::ffi::CALLBACK_SHIM).is_ok()
            && std::process::Command::new(&cc)
                .args(["-shared", "-fPIC", "-O2", "-o"])
                .arg(&lib)
                .arg(&src)
                .status()
                .is_ok_and(|s| s.success());
        if ok {
            libs.push(lib.to_string_lossy().into_owned());
            shim = Some(lib);
        }
    }
    let mut skip_next = false;
    for (i, f) in all.iter().enumerate() {
        if skip_next {
            skip_next = false;
            continue;
        }
        if f.starts_with('-') {
            skip_next = f == "-framework";
            continue;
        }
        if !f.ends_with(".c") {
            libs.push(f.clone());
            continue;
        }
        let lib = std::env::temp_dir().join(format!("lee-ffi-{}-{i}.{ext}", std::process::id()));
        let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
        let ok = std::process::Command::new(&cc)
            .args(["-shared", "-fPIC", "-O2", "-o"])
            .arg(&lib)
            .arg(f)
            .args(shim.iter())
            .args(&flags)
            .status()
            .is_ok_and(|s| s.success());
        if !ok {
            return Err(format!("cannot compile `{f}` with {cc}"));
        }
        libs.push(lib.to_string_lossy().into_owned());
    }
    Ok(libs)
}

/// `lee run -O FILE`: build the program natively (as `lee build`, into
/// the cache: `~/.lee/cache/run/`) and run the executable, which is much
/// faster than the VM for programs that compute. Only `main` runs (no
/// `#eval`).
fn run_native(mut o: Opts, prog_args: Vec<String>) -> ExitCode {
    use std::hash::{Hash, Hasher};
    let Some(dir) = toolchain::cache_dir() else {
        eprintln!("lee run -O: needs the cache (LEE_CACHE_DIR is empty)");
        return ExitCode::from(2);
    };
    let file = std::fs::canonicalize(&o.files[0]).unwrap_or_else(|_| o.files[0].clone().into());
    let mut hs = std::collections::hash_map::DefaultHasher::new();
    file.hash(&mut hs);
    let stem = file
        .file_stem()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let dir = dir.join("run").join(format!("{:016x}", hs.finish()));
    let _ = std::fs::create_dir_all(&dir);
    let exe = dir.join(stem);
    o.out = Some(exe.to_string_lossy().into_owned());
    let h = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || build(&o))
        .expect("spawn");
    let c = h.join().unwrap_or(ExitCode::from(3));
    if c != ExitCode::SUCCESS {
        return c;
    }
    match std::process::Command::new(&exe).args(&prog_args).status() {
        Ok(st) => match st.code() {
            Some(k) => ExitCode::from(k as u8),
            None => ExitCode::from(1),
        },
        Err(e) => {
            eprintln!("lee run -O: cannot run {}: {e}", exe.display());
            ExitCode::from(2)
        }
    }
}

fn run(o: &Opts, prog_args: Vec<String>) -> ExitCode {
    let el = match elaborate(o) {
        Ok(el) => el,
        Err(c) => return c,
    };
    match ffi_libs(o) {
        Ok(libs) => lee_vm::ffi::add_libs(&libs),
        Err(e) => {
            eprintln!("lee run: {e}");
            return ExitCode::from(2);
        }
    }
    let defs: std::collections::HashMap<_, _> = el
        .st
        .runtime
        .iter()
        .map(|(n, d)| (n.clone(), (d.lparams.clone(), d.value.clone())))
        .collect();
    let src = lee_vm::Source {
        env: el.env(),
        defs: &defs,
        externs: &el.st.externs,
        inline: &el.st.macro_inline,
    };
    let out = Box::new(std::io::BufWriter::new(std::io::stdout()));
    let mut prog = lee_vm::Program::new(src, out);
    prog.m.args = prog_args;
    let file = &o.files[0];
    let fail = |prog: &mut lee_vm::Program, pos: lee_syntax::lexer::Pos, msg: String| {
        prog.flush();
        if let Some(c) = lee_vm::vm::exit_code(&msg) {
            return ExitCode::from(c);
        }
        eprintln!("{file}:{}:{}: {msg}", pos.line, pos.col);
        ExitCode::from(1)
    };
    let evals: Vec<_> = if o.no_eval {
        vec![]
    } else {
        let from = o.eval_from.unwrap_or(0);
        let mut v: Vec<_> = el
            .st
            .evals
            .iter()
            .filter(|ev| ev.pos.line as u64 >= from as u64)
            .collect();
        if o.eval_last {
            v = v.pop().into_iter().collect();
        }
        v
    };
    for ev in evals {
        let v = match prog.eval(&ev.value) {
            Ok(v) => v,
            Err(e) => return fail(&mut prog, ev.pos, e),
        };
        let (h, args) = ev.ty.unfold_apps();
        if h.const_name().map(|n| &**n) == Some("IO") && args.len() == 1 {
            let r = match prog.run_io(v) {
                Ok(r) => r,
                Err(e) => return fail(&mut prog, ev.pos, e),
            };
            let unit = args[0].const_name().map(|n| &**n) == Some("Unit")
                || args[0].const_name().map(|n| &**n) == Some("PUnit");
            if !unit {
                let s = prog.show(&r, &args[0]);
                let _ = writeln!(prog.m.out, "{s}");
            }
        } else if ev.raw {
            let s = v.to_string_value().unwrap_or_default();
            let _ = writeln!(prog.m.out, "{s}");
        } else {
            let s = prog.show(&v, &ev.ty);
            let _ = writeln!(prog.m.out, "{s}");
        }
    }
    // With `--eval-from LINE` (`--eval-last`: from the last `#eval`), a
    // notebook's earlier cells are not rerun: `main` runs only if it is
    // defined from that line on (rubook).
    let from = if o.eval_last {
        el.st.evals.last().map(|ev| ev.pos.line as u64)
    } else {
        o.eval_from.map(|l| l as u64)
    };
    let main_here = match (from, el.st.decl_pos.get("main")) {
        (Some(l), Some((_, p))) => p.line as u64 >= l,
        _ => true,
    };
    if main_here && el.env().get("main").is_some() {
        // `main : IO Unit`, `IO UInt32`, or the same after `List String →`
        // (the command-line arguments), as in Lean.
        let shape = match main_shape(&el.env().get("main").unwrap().ty) {
            Ok(s) => s,
            Err(t) => {
                eprintln!(
                    "{file}: `main` has type `{t}`; it must be `IO Unit`, `IO UInt32`, \
                     `List String → IO Unit` or `List String → IO UInt32`"
                );
                return ExitCode::from(1);
            }
        };
        // `main`: `None` on success, else the exit status.
        let run_main = |prog: &mut lee_vm::Program| -> Option<u8> {
            let r = prog
                .optimize(&["main".into()])
                .and_then(|_| prog.eval(&lee_core::Expr::cnst("main".into(), vec![])))
                .and_then(|v| {
                    if shape.0 {
                        let args = lee_vm::value::Value::list(
                            prog.m
                                .args
                                .iter()
                                .map(|a| lee_vm::value::Value::string(a))
                                .collect(),
                        );
                        prog.m.call(v, vec![args])
                    } else {
                        Ok(v)
                    }
                })
                .and_then(|v| prog.run_io(v));
            prog.flush();
            match r {
                Ok(v) if shape.1 => match exit_status(&v) {
                    Some(0) => None,
                    Some(c) => Some(c),
                    None => None,
                },
                Ok(_) => None,
                Err(e) => {
                    if let Some(c) = lee_vm::vm::exit_code(&e) {
                        return Some(c);
                    }
                    eprintln!("{file}: {e}");
                    Some(1)
                }
            }
        };
        // A `--ffi` library's `lee_platform_main` takes the main thread.
        let hook = match lee_vm::ffi::platform_main() {
            Ok(h) => h,
            Err(e) => {
                eprintln!("lee run: {e}");
                return ExitCode::from(2);
            }
        };
        if let Some(h) = hook {
            let mut argv = vec![file.clone()];
            argv.extend(prog.m.args.iter().cloned());
            mainthread::run_with_hook(h, argv, || run_main(&mut prog));
        }
        if let Some(c) = run_main(&mut prog) {
            return ExitCode::from(c);
        }
    }
    prog.flush();
    ExitCode::SUCCESS
}

/// The runtime compiled once (an LTO object, so it still inlines into the
/// program at link time) and kept in the cache, keyed by the runtime's
/// source and the C compiler: a build then compiles only the program.
/// Falls back to the source when there is no cache or the compile fails.
fn runtime_object(cc: &str, rt: &std::path::Path) -> std::path::PathBuf {
    use std::hash::{Hash, Hasher};
    let src = rt.join("lee.c");
    let (Ok(c), Ok(h), Some(dir)) = (
        std::fs::read(&src),
        std::fs::read(rt.join("lee.h")),
        toolchain::cache_dir(),
    ) else {
        return src;
    };
    let mut hs = std::collections::hash_map::DefaultHasher::new();
    (c, h, cc, "-std=gnu11 -O2 -flto", env!("CARGO_PKG_VERSION")).hash(&mut hs);
    let dir = dir.join("runtime");
    let obj = dir.join(format!("lee-{:016x}.o", hs.finish()));
    if obj.exists() {
        return obj;
    }
    let tmp = dir.join(format!("lee-{}.o.tmp", std::process::id()));
    let ok = std::fs::create_dir_all(&dir).is_ok()
        && std::process::Command::new(cc)
            .args(["-std=gnu11", "-O2", "-w", "-flto", "-c", "-I"])
            .arg(rt)
            .arg(&src)
            .arg("-o")
            .arg(&tmp)
            .status()
            .is_ok_and(|s| s.success())
        && std::fs::rename(&tmp, &obj).is_ok();
    if ok {
        obj
    } else {
        let _ = std::fs::remove_file(&tmp);
        src
    }
}

/// What `main`'s type is: (takes the argument list, returns `UInt32`), or
/// the type's text when it is none of the four forms.
fn main_shape(ty: &lee_core::Expr) -> Result<(bool, bool), String> {
    use lee_core::expr::Kind;
    let is = |e: &lee_core::Expr, n: &str| e.const_name().is_some_and(|c| c.to_string() == n);
    let (args, io) = match ty.kind() {
        Kind::Pi(_, t, body) => {
            let (h, xs) = t.unfold_apps();
            if !(is(&h, "List") && xs.len() == 1 && is(&xs[0], "String")) || body.bvar_range() > 0 {
                return Err(format!("{ty:?}"));
            }
            (true, body.clone())
        }
        _ => (false, ty.clone()),
    };
    let (h, xs) = io.unfold_apps();
    if !is(&h, "IO") || xs.len() != 1 {
        return Err(format!("{ty:?}"));
    }
    if is(&xs[0], "Unit") || is(&xs[0], "PUnit") {
        Ok((args, false))
    } else if is(&xs[0], "UInt32") {
        Ok((args, true))
    } else {
        Err(format!("{ty:?}"))
    }
}

/// The exit status a `UInt32` result gives (its low 8 bits, as on Unix).
fn exit_status(v: &lee_vm::value::Value) -> Option<u8> {
    use lee_vm::value::Value;
    match v {
        Value::Nat(n) => Some((*n & 0xff) as u8),
        Value::Ctor(c) if c.fields.len() == 1 => exit_status(&c.fields[0]),
        _ => None,
    }
}

/// The proof cache's entries: path, size, last use.
fn cache_entries(dir: &std::path::Path) -> Vec<(std::path::PathBuf, u64, std::time::SystemTime)> {
    let mut out = Vec::new();
    let Ok(subs) = std::fs::read_dir(dir) else {
        return out;
    };
    for sub in subs.flatten() {
        let Ok(files) = std::fs::read_dir(sub.path()) else {
            continue;
        };
        for f in files.flatten() {
            let p = f.path();
            if p.extension().is_some_and(|e| e == "core") {
                if let Ok(m) = f.metadata() {
                    let used = m.modified().unwrap_or(std::time::UNIX_EPOCH);
                    out.push((p, m.len(), used));
                }
            }
        }
    }
    out
}

/// `LEE_CACHE_STATS=1`: how many proofs came from the cache.
fn cache_stats() {
    if std::env::var_os("LEE_CACHE_STATS").is_some() {
        use std::sync::atomic::Ordering::Relaxed;
        eprintln!(
            "cache: {} hits, {} stored",
            lee_elab::cache::HITS.load(Relaxed),
            lee_elab::cache::STORED.load(Relaxed)
        );
    }
}

fn main() -> ExitCode {
    // The standard library joins the module search path; before any
    // thread starts, since it sets an environment variable.
    toolchain::setup_path();
    // Elaboration recurses deeply (evaluation in `decide` and `run_tac`):
    // every command gets a larger stack. 256 MiB is reserved, not used:
    // evaluation stops at 20000 levels, about 70 MB in all.
    // The main thread serves `lee_platform_main` hooks (`mainthread`).
    let rx = mainthread::init();
    let worker = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| {
            let c = real_main();
            cache_stats();
            c
        })
        .expect("spawn");
    mainthread::serve(rx, worker).unwrap_or(ExitCode::from(3))
}

fn real_main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(cmd) = args.first() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    // The project's dependencies, for the commands that read Lee code.
    if matches!(
        cmd.as_str(),
        "check" | "dump" | "run" | "build" | "report" | "test" | "lsp" | "doc"
    ) {
        if let Err(e) = deps::setup() {
            eprintln!("lee: {e}");
            return ExitCode::from(2);
        }
    }
    let dep_cmd = |r: Result<(), String>| match r {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("lee {cmd}: {e}");
            ExitCode::from(2)
        }
    };
    match cmd.as_str() {
        "add" => dep_cmd(deps::add(&args[1..])),
        "remove" => dep_cmd(deps::remove(&args[1..])),
        "update" => dep_cmd(deps::update(&args[1..])),
        "tree" => dep_cmd(deps::tree()),
        "version" | "--version" => {
            println!("lee {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        "lsp" => lsp::serve(),
        "test" => test::main(&args[1..]),
        "fmt" => fmt::main(&args[1..]),
        "self" => selfupdate::main(&args[1..]),
        "search" | "publish" => {
            let r = if args[0] == "search" {
                registry::search(&args[1..])
            } else {
                registry::publish(&args[1..])
            };
            match r {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("lee {}: {e}", args[0]);
                    ExitCode::from(1)
                }
            }
        }
        "doc" => {
            let a = args[1..].to_vec();
            let h = std::thread::Builder::new()
                .stack_size(1 << 30)
                .spawn(move || doc::main(&a, render))
                .expect("spawn");
            h.join().unwrap_or(ExitCode::from(3))
        }
        "cache" => {
            let Some(dir) = toolchain::cache_dir().map(|d| d.join("proofs")) else {
                eprintln!("lee cache: the proof cache is off (LEE_CACHE_DIR is empty)");
                return ExitCode::from(2);
            };
            let entries = cache_entries(&dir);
            let now = std::time::SystemTime::now();
            let age_days = |t: std::time::SystemTime| {
                now.duration_since(t)
                    .map(|d| d.as_secs() / 86400)
                    .unwrap_or(0)
            };
            match args[1..].iter().map(|s| s.as_str()).collect::<Vec<_>>()[..] {
                ["stats"] => {
                    let bytes: u64 = entries.iter().map(|e| e.1).sum();
                    println!("cache        {}", dir.display());
                    println!("entries      {}", entries.len());
                    println!("size         {:.1} MB", bytes as f64 / 1e6);
                    if let Some(t) = entries.iter().map(|e| e.2).min() {
                        println!("oldest use   {} days ago", age_days(t));
                    }
                    ExitCode::SUCCESS
                }
                ["prune"] | ["prune", "--days", _] => {
                    let days = match args.get(3).map(|d| d.parse::<u64>()) {
                        None => 30,
                        Some(Ok(d)) => d,
                        Some(Err(_)) => {
                            eprintln!("usage: lee cache prune [--days N]");
                            return ExitCode::from(2);
                        }
                    };
                    let (mut n, mut bytes) = (0usize, 0u64);
                    for (p, size, used) in &entries {
                        if age_days(*used) >= days && std::fs::remove_file(p).is_ok() {
                            n += 1;
                            bytes += size;
                        }
                    }
                    println!(
                        "removed {n} of {} proofs ({:.1} MB) not used for {days} days",
                        entries.len(),
                        bytes as f64 / 1e6
                    );
                    ExitCode::SUCCESS
                }
                _ => {
                    eprintln!("usage: lee cache stats | lee cache prune [--days N]");
                    ExitCode::from(2)
                }
            }
        }
        "clean" => {
            let cache = match &args[1..] {
                [] => false,
                [c] if c == "--cache" => true,
                _ => {
                    eprintln!("usage: lee clean [--cache]");
                    return ExitCode::from(2);
                }
            };
            let mut what = Vec::new();
            if let Some(Ok(p)) = project::find() {
                what.push(p.root.join("build"));
            }
            if cache {
                what.extend(toolchain::cache_dir());
            }
            if what.is_empty() {
                eprintln!("lee clean: not in a project (give --cache to clear the proof cache)");
                return ExitCode::from(2);
            }
            for d in what {
                if d.exists() {
                    if let Err(e) = std::fs::remove_dir_all(&d) {
                        eprintln!("lee clean: cannot remove {}: {e}", d.display());
                        return ExitCode::from(1);
                    }
                    println!("removed {}", d.display());
                }
            }
            ExitCode::SUCCESS
        }
        "env" => {
            println!("version      {}", env!("CARGO_PKG_VERSION"));
            match toolchain::home() {
                Ok((h, src)) => println!("home         {} ({})", h.display(), src.describe()),
                Err(e) => println!("home         none: {e}"),
            }
            if let Some(d) = toolchain::data_dir() {
                println!("data         {}", d.display());
            }
            match toolchain::cache_dir() {
                Some(d) => println!("cache        {}", d.display()),
                None => println!("cache        off"),
            }
            println!(
                "LEE_PATH     {}",
                std::env::var("LEE_PATH").unwrap_or_default()
            );
            match project::find() {
                Some(Ok(p)) => println!("project      {} ({})", p.name, p.root.display()),
                Some(Err(e)) => println!("project      error: {e}"),
                None => println!("project      none"),
            }
            ExitCode::SUCCESS
        }
        "new" => {
            let lib = args[1..].iter().any(|a| a == "--lib");
            let rest: Vec<&String> = args[1..].iter().filter(|a| *a != "--lib").collect();
            let [name] = rest[..] else {
                eprintln!("usage: lee new [--lib] NAME");
                return ExitCode::from(2);
            };
            let dir = std::path::Path::new(name);
            if dir.exists() {
                eprintln!("lee new: {name} already exists (use `lee init` inside it)");
                return ExitCode::from(2);
            }
            match project::create(dir, name, lib) {
                Ok(()) if lib => {
                    println!("created library `{name}`: cd {name} && lee test");
                    ExitCode::SUCCESS
                }
                Ok(()) => {
                    println!("created project `{name}`: cd {name} && lee run");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("lee new: {e}");
                    ExitCode::from(2)
                }
            }
        }
        "init" => {
            let lib = args[1..].iter().any(|a| a == "--lib");
            let rest: Vec<String> = args[1..]
                .iter()
                .filter(|a| *a != "--lib")
                .cloned()
                .collect();
            let name = match &rest[..] {
                [] => std::env::current_dir()
                    .ok()
                    .and_then(|d| d.file_name().map(|n| n.to_string_lossy().into_owned()))
                    .unwrap_or_default(),
                [n] => n.clone(),
                _ => {
                    eprintln!("usage: lee init [--lib] [NAME]");
                    return ExitCode::from(2);
                }
            };
            match project::create(std::path::Path::new("."), &name, lib) {
                Ok(()) => {
                    println!("created project `{name}`: lee run");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("lee init: {e}");
                    ExitCode::from(2)
                }
            }
        }
        "help" | "-h" | "--help" => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        "check" | "dump" => {
            let o = match parse_opts(&args[1..]) {
                Ok(o) => o,
                Err(e) => {
                    eprintln!("lee {cmd}: {e} (see `lee help`)");
                    return ExitCode::from(2);
                }
            };
            if cmd == "dump" && o.core == o.ir {
                eprintln!("lee dump: say what to dump: --core or --ir");
                return ExitCode::from(2);
            }
            let el = match elaborate(&o) {
                Ok(el) => el,
                Err(c) => return c,
            };
            if cmd == "dump" && o.ir {
                return dump_ir(&el);
            } else if cmd == "dump" {
                print!("{}", el.core_text(o.all));
            } else if !o.json {
                println!("ok: {} declarations", el.user_commands());
            } else {
                println!("{{\"ok\":true,\"declarations\":{}}}", el.user_commands());
            }
            ExitCode::SUCCESS
        }
        "run" => {
            // Arguments after the file go to the program.
            let rest = &args[1..];
            // The file is the first argument that is neither an option nor
            // an option's value.
            // `--` ends the options when there is no file (a project).
            let (mut split, mut args_from) = (rest.len(), rest.len());
            let mut i = 0;
            while i < rest.len() {
                if rest[i] == "--" {
                    (split, args_from) = (i, i + 1);
                    break;
                } else if rest[i] == "-o" || rest[i] == "--ffi" || rest[i] == "--eval-from" {
                    i += 2;
                } else if rest[i].starts_with('-') {
                    i += 1;
                } else {
                    (split, args_from) = (i + 1, i + 1);
                    break;
                }
            }
            let o = match parse_opts(&rest[..split]) {
                Ok(o) => o,
                Err(e) => {
                    eprintln!("lee run: {e} (see `lee help`)");
                    return ExitCode::from(2);
                }
            };
            // `lee run FILE -- a b`: the `--` after the file is not an
            // argument of the program (leedb #6).
            if split == args_from && rest.get(args_from).map(|a| a.as_str()) == Some("--") {
                args_from += 1;
            }
            let prog_args: Vec<String> = rest[args_from.min(rest.len())..].to_vec();
            if o.native {
                return run_native(o, prog_args);
            }
            // Deep recursion in erasure and in freeing long lists needs room.
            let h = std::thread::Builder::new()
                .stack_size(1 << 30)
                .spawn(move || run(&o, prog_args))
                .expect("spawn");
            h.join().unwrap_or(ExitCode::from(3))
        }
        "build" => {
            let o = match parse_opts(&args[1..]) {
                Ok(o) => o,
                Err(e) => {
                    eprintln!("lee build: {e} (see `lee help`)");
                    return ExitCode::from(2);
                }
            };
            let h = std::thread::Builder::new()
                .stack_size(1 << 30)
                .spawn(move || build(&o))
                .expect("spawn");
            h.join().unwrap_or(ExitCode::from(3))
        }
        "report" => {
            let o = match parse_opts(&args[1..]) {
                Ok(o) => o,
                Err(e) => {
                    eprintln!("lee {cmd}: {e} (see `lee help`)");
                    return ExitCode::from(2);
                }
            };
            let el = match elaborate(&o) {
                Ok(el) => el,
                Err(c) => return c,
            };
            let r = el.trust_report();
            if o.json {
                let q = |s: &str| format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""));
                let parts: Vec<String> = r
                    .iter()
                    .map(|(k, v)| {
                        let items: Vec<String> = v.iter().map(|x| q(x)).collect();
                        format!("{}:[{}]", q(k), items.join(","))
                    })
                    .collect();
                println!("{{{}}}", parts.join(","));
            } else {
                for (k, v) in &r {
                    if v.is_empty() {
                        println!("{k}: none");
                    } else {
                        println!("{k}:");
                        for x in v {
                            println!("  {x}");
                        }
                    }
                }
            }
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("lee: unknown command `{other}` (see `lee help`)");
            ExitCode::from(2)
        }
    }
}
