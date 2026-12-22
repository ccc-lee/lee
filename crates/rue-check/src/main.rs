//! `rue-check`: rechecks `.core` files with the kernel alone.

use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
        eprintln!("usage: rue-check [--show NAME] [--allow-axioms A,B] FILE.core...");
        return ExitCode::from(2);
    }
    eprintln!("rue-check: the kernel is not implemented yet");
    ExitCode::from(2)
}
