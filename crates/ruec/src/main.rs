//! `ruec`: the Rue compiler driver.

use std::process::ExitCode;

const USAGE: &str = "\
usage: ruec <command> [options] FILE...

commands:
  check [--json] FILE        elaborate and kernel-check a file
  dump --core [--all] FILE   print the checked declarations as .core text
                             (--all: with the Rue prelude, for rue-check)
  run FILE                   check and run a file on the VM
  build FILE                 compile a file to an executable
  report --json              list what a run took on trust
  version                    print the version

exit codes: 0 ok, 1 the file has errors, 2 usage or unreadable file";

struct Opts {
    json: bool,
    core: bool,
    all: bool,
    files: Vec<String>,
}

fn parse_opts(args: &[String]) -> Result<Opts, String> {
    let mut o = Opts {
        json: false,
        core: false,
        all: false,
        files: vec![],
    };
    for a in args {
        match a.as_str() {
            "--json" => o.json = true,
            "--core" => o.core = true,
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
            if cmd == "dump" && !o.core {
                eprintln!("ruec dump: say what to dump: --core");
                return ExitCode::from(2);
            }
            let el = match elaborate(&o) {
                Ok(el) => el,
                Err(c) => return c,
            };
            if cmd == "dump" {
                print!("{}", el.core_text(o.all));
            } else if !o.json {
                println!("ok: {} declarations", el.user_commands());
            } else {
                println!("{{\"ok\":true,\"declarations\":{}}}", el.user_commands());
            }
            ExitCode::SUCCESS
        }
        "run" | "build" | "report" => {
            eprintln!("ruec {cmd}: not implemented yet");
            ExitCode::from(2)
        }
        other => {
            eprintln!("ruec: unknown command `{other}`\n{USAGE}");
            ExitCode::from(2)
        }
    }
}
