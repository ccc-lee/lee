//! `ruec`: the Rue compiler driver.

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
  build FILE                 compile a file to an executable
  report --json              list what a run took on trust
  version                    print the version

exit codes: 0 ok, 1 the file has errors, 2 usage or unreadable file";

struct Opts {
    json: bool,
    core: bool,
    ir: bool,
    all: bool,
    files: Vec<String>,
}

fn parse_opts(args: &[String]) -> Result<Opts, String> {
    let mut o = Opts {
        json: false,
        core: false,
        ir: false,
        all: false,
        files: vec![],
    };
    for a in args {
        match a.as_str() {
            "--json" => o.json = true,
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

/// Runs the `#eval` commands in order, then `main` if there is one.
fn run(o: &Opts, prog_args: Vec<String>) -> ExitCode {
    let el = match elaborate(o) {
        Ok(el) => el,
        Err(c) => return c,
    };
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
    for ev in &el.st.evals {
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
            let split = rest
                .iter()
                .position(|a| !a.starts_with('-'))
                .map(|i| i + 1)
                .unwrap_or(rest.len());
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
        "build" | "report" => {
            eprintln!("ruec {cmd}: not implemented yet");
            ExitCode::from(2)
        }
        other => {
            eprintln!("ruec: unknown command `{other}`\n{USAGE}");
            ExitCode::from(2)
        }
    }
}
