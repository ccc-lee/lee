//! `ruec`: the Rue compiler driver.

mod lsp;

use std::io::Write;
use std::process::ExitCode;

const USAGE: &str = "\
usage: ruec <command> [options] FILE...

commands:
  check [--json] FILE        elaborate and kernel-check a file
  dump --core [--all] FILE   print the checked declarations as .core text
                             (--all: with the Rue prelude, for rue-check)
  dump --ir FILE             print the erased program reachable from `main`
  run FILE                   check and run a file on the VM
  build [-o OUT] FILE        compile a file to an executable: the Rue backend
                             (compiler/back) turns `dump --ir` into C, then cc
  build --target riscv64 FILE  cross-compile for bare RISC-V 64 with
                             riscv64-unknown-elf-gcc (or $RUE_TARGET_CC);
                             run it with `spike pk OUT`
  build --target riscv64-virt FILE  the same, bare metal on QEMU `virt`:
                             qemu-system-riscv64 -machine virt -bios none
                             -m 512M -nographic -kernel OUT
  run --no-eval FILE         run `main` only, without the `#eval` commands
  --ffi PATH                 (run, build) C code for `@[extern_c]` functions:
                             a .c file (compiled for `run`), or for `run` a
                             shared library, for `build` anything cc links
  report [--json] FILE       list what the file takes on trust beyond the
                             kernel: axioms (smt's too), @[trusted] and
                             @[unsafe] definitions, primitives, C functions
  lsp                        a language server on stdin/stdout: diagnostics
                             when a file is opened or saved
  version                    print the version

exit codes: 0 ok, 1 the file has errors, 2 usage or unreadable file";

struct Opts {
    json: bool,
    core: bool,
    ir: bool,
    all: bool,
    no_eval: bool,
    out: Option<String>,
    files: Vec<String>,
    /// `--ffi PATH`: C code for `@[extern_c]` functions.
    ffi: Vec<String>,
    /// `--target riscv64`: build for bare RISC-V 64 (newlib).
    target: Option<String>,
}

fn parse_opts(args: &[String]) -> Result<Opts, String> {
    let mut o = Opts {
        json: false,
        core: false,
        ir: false,
        all: false,
        no_eval: false,
        out: None,
        files: vec![],
        ffi: vec![],
        target: None,
    };
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--no-eval" => o.no_eval = true,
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
    if o.files.len() != 1 {
        return Err("expected one file".into());
    }
    Ok(o)
}

/// Elaborates the file; prints diagnostics. `None` on error.
fn elaborate(o: &Opts) -> Result<rue_elab::Elaborator, ExitCode> {
    let file = &o.files[0];
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("ruec: cannot read {file}: {e}");
            return Err(ExitCode::from(2));
        }
    };
    let mut el = rue_elab::Elaborator::new();
    match el.elab_file(file, &src) {
        Ok(()) => {
            for m in &el.st.messages {
                println!("{m}");
            }
            Ok(el)
        }
        Err(d) => {
            if o.json {
                eprintln!("{}", d.to_json());
            } else {
                eprintln!("{d}");
            }
            Err(ExitCode::from(1))
        }
    }
}

/// The erased program reachable from `main`.
fn dump_ir(el: &rue_elab::Elaborator) -> ExitCode {
    let defs: std::collections::HashMap<_, _> = el
        .st
        .runtime
        .iter()
        .map(|(n, d)| (n.clone(), (d.lparams.clone(), d.value.clone())))
        .collect();
    let src = rue_vm::Source {
        env: el.env(),
        defs: &defs,
        externs: &el.st.externs,
        inline: &el.st.macro_inline,
    };
    match rue_vm::export::export(&src, &["main".into()]) {
        Ok(t) => {
            print!("{t}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("ruec dump --ir: {e}");
            ExitCode::from(1)
        }
    }
}

/// The directory with `runtime/` and `compiler/`: `RUE_HOME`, else the
/// first ancestor of the `ruec` executable that has them.
fn rue_home() -> Option<std::path::PathBuf> {
    if let Ok(h) = std::env::var("RUE_HOME") {
        return Some(h.into());
    }
    let exe = std::env::current_exe().ok()?;
    exe.ancestors()
        .find(|d| d.join("runtime/rue.h").is_file() && d.join("compiler/back/Back.rue").is_file())
        .map(|d| d.to_path_buf())
}

fn mtime(p: &std::path::Path) -> Option<std::time::SystemTime> {
    std::fs::metadata(p).and_then(|m| m.modified()).ok()
}

/// The native backend, `target/rue-back` under the Rue home: built with the
/// VM-hosted backend when missing or older than its sources or `ruec`.
fn native_backend(home: &std::path::Path) -> Result<std::path::PathBuf, ExitCode> {
    let exe = home.join("target/rue-back");
    let src = home.join("compiler/back/Back.rue");
    let deps = [
        src.clone(),
        home.join("compiler/back/Ir.rue"),
        home.join("runtime/rue.c"),
        home.join("runtime/rue.h"),
        std::env::current_exe().unwrap_or_default(),
    ];
    let fresh = match mtime(&exe) {
        Some(t) => deps.iter().all(|d| mtime(d).is_some_and(|m| m <= t)),
        None => false,
    };
    if fresh {
        return Ok(exe);
    }
    let _ = std::fs::create_dir_all(home.join("target"));
    // Build beside the final name, then rename, so that concurrent builds
    // never see a partial executable.
    let tmp = home.join(format!("target/rue-back.{}", std::process::id()));
    let o = Opts {
        json: false,
        core: false,
        ir: false,
        all: false,
        no_eval: false,
        out: Some(tmp.to_string_lossy().into_owned()),
        files: vec![src.to_string_lossy().into_owned()],
        ffi: vec![],
        target: None,
    };
    let c = build_with(&o, home, None);
    if c != ExitCode::SUCCESS {
        return Err(c);
    }
    if let Err(e) = std::fs::rename(&tmp, &exe) {
        eprintln!("ruec build: cannot install {}: {e}", exe.display());
        return Err(ExitCode::from(2));
    }
    for ext in ["ir", "c"] {
        let _ = std::fs::remove_file(format!("{}.{ext}", tmp.display()));
    }
    Ok(exe)
}

/// `ruec build`: the IR goes to `OUT.ir`, the backend writes `OUT.c`, and
/// cc links it with the runtime. The backend is the native `rue-back`
/// unless `RUE_VM_BACKEND` is set.
fn build(o: &Opts) -> ExitCode {
    let Some(home) = rue_home() else {
        eprintln!("ruec build: cannot find the Rue runtime; set RUE_HOME");
        return ExitCode::from(2);
    };
    let back = if std::env::var("RUE_VM_BACKEND").is_ok() {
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
        .unwrap_or_else(|| file.with_extension("").to_string_lossy().into_owned());
    let (ir_path, c_path) = (format!("{out}.ir"), format!("{out}.c"));
    let defs: std::collections::HashMap<_, _> = el
        .st
        .runtime
        .iter()
        .map(|(n, d)| (n.clone(), (d.lparams.clone(), d.value.clone())))
        .collect();
    let src = rue_vm::Source {
        env: el.env(),
        defs: &defs,
        externs: &el.st.externs,
        inline: &el.st.macro_inline,
    };
    let mut roots: Vec<rue_core::Name> = vec!["main".into()];
    roots.extend(el.st.exports.iter().map(|e| e.1.as_str().into()));
    let ir = match rue_vm::export::export(&src, &roots) {
        Ok(mut t) => {
            // `@[export_c]`: the C symbol, the function it runs, its arity.
            for (sym, f, n) in &el.st.exports {
                t.push_str(&format!("(export \"{sym}\" \"{f}\" {n})\n"));
            }
            t
        }
        Err(e) => {
            eprintln!("ruec build: {e}");
            return ExitCode::from(1);
        }
    };
    if let Err(e) = std::fs::write(&ir_path, ir) {
        eprintln!("ruec build: cannot write {ir_path}: {e}");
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
                out: None,
                ffi: vec![],
                target: None,
                files: vec![home
                    .join("compiler/back/Back.rue")
                    .to_string_lossy()
                    .into_owned()],
            };
            run(&back, vec![ir_path.clone(), c_path.clone()]) == ExitCode::SUCCESS
        }
    };
    if !ok {
        eprintln!("ruec build: the backend failed on {ir_path}");
        return ExitCode::from(1);
    }
    let rt = home.join("runtime");
    // `--target riscv64` builds with a bare-metal cross compiler (newlib,
    // run it with `spike pk`): no threads, so the runtime runs `main` on
    // the main stack.
    let bare = o.target.is_some();
    // `riscv64-virt`: bare metal on QEMU `virt` (machine mode, no proxy
    // kernel): our start code, system calls and memory map.
    let virt: Vec<std::ffi::OsString> = if o.target.as_deref() == Some("riscv64-virt") {
        let v = rt.join("virt");
        vec![
            "-mcmodel=medany".into(),
            "-nostartfiles".into(),
            "-nostdlib".into(),
            "-Wl,--no-warn-rwx-segments".into(),
            "-T".into(),
            v.join("link.ld").into(),
            v.join("crt.S").into(),
            v.join("trap.S").into(),
            v.join("sys.c").into(),
            "-lc".into(),
            "-lm".into(),
            "-lgcc".into(),
        ]
    } else {
        vec![]
    };
    let cc = if bare {
        std::env::var("RUE_TARGET_CC").unwrap_or_else(|_| "riscv64-unknown-elf-gcc".into())
    } else {
        std::env::var("CC").unwrap_or_else(|_| "cc".into())
    };
    let status = std::process::Command::new(&cc)
        .args(["-std=gnu11", "-O2", "-w", "-I"])
        .arg(&rt)
        .args(if bare { &["-DRUE_NO_THREADS"][..] } else { &[] })
        .arg(&c_path)
        .arg(rt.join("rue.c"))
        .args(&o.ffi)
        .args(&virt)
        .args(["-o", &out])
        .args(if bare { &[][..] } else { &["-lpthread"] })
        .status();
    match status {
        Ok(s) if s.success() => ExitCode::SUCCESS,
        Ok(_) => {
            eprintln!("ruec build: {cc} failed on {c_path}");
            ExitCode::from(1)
        }
        Err(e) => {
            eprintln!("ruec build: cannot run {cc}: {e}");
            ExitCode::from(2)
        }
    }
}

/// Runs the `#eval` commands in order, then `main` if there is one.
/// The shared libraries for `run --ffi`: `.c` files are compiled first.
fn ffi_libs(o: &Opts) -> Result<Vec<String>, String> {
    let mut libs = Vec::new();
    for (i, f) in o.ffi.iter().enumerate() {
        if !f.ends_with(".c") {
            libs.push(f.clone());
            continue;
        }
        let ext = if cfg!(target_os = "macos") {
            "dylib"
        } else {
            "so"
        };
        let lib = std::env::temp_dir().join(format!("rue-ffi-{}-{i}.{ext}", std::process::id()));
        let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
        let ok = std::process::Command::new(&cc)
            .args(["-shared", "-fPIC", "-O2", "-o"])
            .arg(&lib)
            .arg(f)
            .status()
            .is_ok_and(|s| s.success());
        if !ok {
            return Err(format!("cannot compile `{f}` with {cc}"));
        }
        libs.push(lib.to_string_lossy().into_owned());
    }
    Ok(libs)
}

fn run(o: &Opts, prog_args: Vec<String>) -> ExitCode {
    let el = match elaborate(o) {
        Ok(el) => el,
        Err(c) => return c,
    };
    match ffi_libs(o) {
        Ok(libs) => rue_vm::ffi::add_libs(&libs),
        Err(e) => {
            eprintln!("ruec run: {e}");
            return ExitCode::from(2);
        }
    }
    let defs: std::collections::HashMap<_, _> = el
        .st
        .runtime
        .iter()
        .map(|(n, d)| (n.clone(), (d.lparams.clone(), d.value.clone())))
        .collect();
    let src = rue_vm::Source {
        env: el.env(),
        defs: &defs,
        externs: &el.st.externs,
        inline: &el.st.macro_inline,
    };
    let out = Box::new(std::io::BufWriter::new(std::io::stdout()));
    let mut prog = rue_vm::Program::new(src, out);
    prog.m.args = prog_args;
    let file = &o.files[0];
    let fail = |prog: &mut rue_vm::Program, pos: rue_syntax::lexer::Pos, msg: String| {
        prog.flush();
        eprintln!("{file}:{}:{}: {msg}", pos.line, pos.col);
        ExitCode::from(1)
    };
    let evals = if o.no_eval { &[][..] } else { &el.st.evals[..] };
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
        } else {
            let s = prog.show(&v, &ev.ty);
            let _ = writeln!(prog.m.out, "{s}");
        }
    }
    if el.env().get("main").is_some() {
        let r = prog
            .eval(&rue_core::Expr::cnst("main".into(), vec![]))
            .and_then(|v| prog.run_io(v));
        if let Err(e) = r {
            prog.flush();
            eprintln!("{file}: {e}");
            return ExitCode::from(1);
        }
    }
    prog.flush();
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    // Elaboration recurses deeply (evaluation in `decide` and `run_tac`):
    // every command gets a larger stack. 256 MiB is reserved, not used:
    // evaluation stops at 20000 levels, about 70 MB in all.
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(real_main)
        .expect("spawn")
        .join()
        .unwrap_or(ExitCode::from(3))
}

fn real_main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(cmd) = args.first() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    match cmd.as_str() {
        "version" | "--version" => {
            println!("ruec {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        "lsp" => lsp::serve(),
        "help" | "-h" | "--help" => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        "check" | "dump" => {
            let o = match parse_opts(&args[1..]) {
                Ok(o) => o,
                Err(e) => {
                    eprintln!("ruec {cmd}: {e}\n{USAGE}");
                    return ExitCode::from(2);
                }
            };
            if cmd == "dump" && o.core == o.ir {
                eprintln!("ruec dump: say what to dump: --core or --ir");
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
            let mut split = rest.len();
            let mut i = 0;
            while i < rest.len() {
                if rest[i] == "-o" || rest[i] == "--ffi" {
                    i += 2;
                } else if rest[i].starts_with('-') {
                    i += 1;
                } else {
                    split = i + 1;
                    break;
                }
            }
            let o = match parse_opts(&rest[..split]) {
                Ok(o) => o,
                Err(e) => {
                    eprintln!("ruec run: {e}\n{USAGE}");
                    return ExitCode::from(2);
                }
            };
            let prog_args: Vec<String> = rest[split..].to_vec();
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
                    eprintln!("ruec build: {e}\n{USAGE}");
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
                    eprintln!("ruec {cmd}: {e}\n{USAGE}");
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
            eprintln!("ruec: unknown command `{other}`\n{USAGE}");
            ExitCode::from(2)
        }
    }
}
