fn main() {
    let path = std::env::args().nth(1).unwrap();
    let src = std::fs::read_to_string(&path).unwrap();
    let mut e = lee_elab::Elaborator::new();
    match e.elab_file(&path, &src) {
        Ok(()) => print!("{}", e.core_text(std::env::var("ALL").is_ok())),
        Err(d) => {
            eprintln!("{d}");
            std::process::exit(1)
        }
    }
}
