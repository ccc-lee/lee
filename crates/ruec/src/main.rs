//! `ruec`: the Rue compiler driver.

use std::process::ExitCode;

const USAGE: &str = "\
usage: ruec <command> [options] FILE...

commands:
  check FILE        type-check a file
  run FILE          check and run a file on the VM
  build FILE        compile a file to an executable
  dump --core FILE  print the elaborated core terms
  report --json     list what a run took on trust
  version           print the version";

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
        "check" | "run" | "build" | "dump" | "report" => {
            eprintln!("ruec {cmd}: not implemented yet");
            ExitCode::from(2)
        }
        other => {
            eprintln!("ruec: unknown command `{other}`\n{USAGE}");
            ExitCode::from(2)
        }
    }
}
