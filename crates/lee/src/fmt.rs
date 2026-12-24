//! `lee fmt`: a conservative formatter. It never changes indentation (Lee
//! is layout-sensitive) or alignment the author chose. It removes trailing
//! whitespace, ends the file with one newline, keeps at most one blank
//! line in a row, and adds a missing space around `:=`, `=>`, `←`, `→`,
//! `↔`, `∧`, `∨` and after `,` (outside strings and comments). It only
//! adds spaces: several spaces in a row may align columns, and stay.
//!
//! A change is kept only when the file parses to the same declarations
//! (positions aside). When the whole result does not, each line's change
//! is tried alone. A file that does not parse by itself (it needs the
//! notation of its imports) only loses trailing whitespace on lines whose
//! tokens stay the same.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

const OPS: [&str; 7] = [":=", "=>", "←", "→", "↔", "∧", "∨"];

/// The declarations of `src`, printed without positions; `None` when it
/// does not parse.
fn shape(src: &str) -> Option<String> {
    let decls = lee_syntax::parse_file(src).ok()?;
    let text = format!("{decls:?}");
    // Drop `Pos { line: N, col: M }`.
    let mut out = String::with_capacity(text.len());
    let mut rest = text.as_str();
    while let Some(i) = rest.find("Pos { line: ") {
        out.push_str(&rest[..i]);
        match rest[i..].find('}') {
            Some(j) => rest = &rest[i + j + 1..],
            None => {
                rest = "";
            }
        }
    }
    out.push_str(rest);
    Some(out)
}

/// One line formatted: trailing whitespace off; operators spaced in code
/// (not in strings, characters or comments). `in_block`: inside a `/- -/`
/// comment at the start of the line; updated for the next line.
fn format_line(line: &str, in_block: &mut usize) -> String {
    // Syntax declarations: their patterns are text (`xs:term,*`) and not
    // in the parsed declarations, so nothing checks a change there.
    let head = line.trim_start();
    if *in_block == 0
        && [
            "macro", "syntax", "notation", "infix", "prefix", "postfix", "elab",
        ]
        .iter()
        .any(|k| head.starts_with(k) && head[k.len()..].starts_with([' ', '_', '(', 'l', 'r']))
    {
        return line.trim_end().to_string();
    }
    let cs: Vec<char> = line.trim_end().chars().collect();
    let indent = cs.iter().take_while(|c| **c == ' ' || **c == '\t').count();
    let mut out: String = cs[..indent].iter().collect();
    let mut i = indent;
    // A space before an operator, unless the line or a bracket is right
    // before it; existing spaces are kept (they may align columns).
    let push_op = |out: &mut String, op: &str| {
        let prev = out.chars().last();
        if out.len() > indent && !matches!(prev, Some(' ' | '(' | '[' | '{' | '⟨')) {
            out.push(' ');
        }
        out.push_str(op);
    };
    while i < cs.len() {
        let c = cs[i];
        let rest: String = cs[i..].iter().take(3).collect();
        if *in_block > 0 {
            if rest.starts_with("-/") {
                *in_block -= 1;
                out.push_str("-/");
                i += 2;
            } else if rest.starts_with("/-") {
                *in_block += 1;
                out.push_str("/-");
                i += 2;
            } else {
                out.push(c);
                i += 1;
            }
            continue;
        }
        if rest.starts_with("--") {
            out.extend(&cs[i..]);
            break;
        }
        if rest.starts_with("/-") {
            *in_block += 1;
            out.push_str("/-");
            i += 2;
            continue;
        }
        if c == '"' {
            // A string, with its escapes, to its end on this line.
            out.push(c);
            i += 1;
            while i < cs.len() {
                out.push(cs[i]);
                if cs[i] == '\\' && i + 1 < cs.len() {
                    out.push(cs[i + 1]);
                    i += 2;
                    continue;
                }
                i += 1;
                if cs[i - 1] == '"' {
                    break;
                }
            }
            continue;
        }
        if c == '\''
            && !(i > 0 && (cs[i - 1].is_alphanumeric() || cs[i - 1] == '_' || cs[i - 1] == '\''))
        {
            // A character literal: 'x' or '\n'.
            let end = if cs.get(i + 1) == Some(&'\\') {
                i + 4
            } else {
                i + 3
            };
            if end <= cs.len() && cs[end - 1] == '\'' {
                out.extend(&cs[i..end]);
                i = end;
                continue;
            }
        }
        if let Some(op) = OPS.iter().find(|op| {
            let n = op.chars().count();
            cs[i..].iter().take(n).copied().eq(op.chars())
                // Not part of a longer symbol (`:=:`, `=>>`, `→→`).
                && cs.get(i + n).is_none_or(|d| !"=>:<-|&".contains(*d))
                && (i == 0 || !"=<>:!|&".contains(cs[i - 1]))
        }) {
            let n = op.chars().count();
            push_op(&mut out, op);
            i += n;
            if i < cs.len() && cs[i] != ' ' {
                out.push(' ');
            }
            continue;
        }
        if c == ',' {
            out.push(',');
            i += 1;
            if i < cs.len() && !matches!(cs[i], ' ' | ')' | ']' | '}' | '⟩' | '*' | '+') {
                out.push(' ');
            }
            continue;
        }
        out.push(c);
        i += 1;
    }
    out
}

/// Blank lines collapsed to one, no blank lines at the end, one final
/// newline.
fn join(lines: &[String]) -> String {
    let mut out = String::new();
    let mut blank = 0;
    for l in lines {
        if l.trim().is_empty() {
            blank += 1;
            continue;
        }
        if blank > 0 && !out.is_empty() {
            out.push('\n');
        }
        blank = 0;
        out.push_str(l);
        out.push('\n');
    }
    out
}

/// The tokens of `src` (with whether a space precedes each), or `None`.
fn tokens(src: &str) -> Option<Vec<(String, bool, u32)>> {
    let ts = lee_syntax::lexer::lex(src).ok()?;
    Some(
        ts.into_iter()
            .map(|t| (format!("{:?}", t.tok), t.space_before, t.pos.line))
            .collect(),
    )
}

/// `src` formatted.
pub fn format(src: &str) -> String {
    let src = src.replace("\r\n", "\n");
    let orig: Vec<String> = src.lines().map(String::from).collect();
    let mut block = 0;
    let formatted: Vec<String> = orig.iter().map(|l| format_line(l, &mut block)).collect();
    let Some(want) = shape(&src) else {
        // Not parseable alone: trailing whitespace only, where the tokens
        // stay the same, and the final newline.
        let mut lines = orig.clone();
        let base = tokens(&src);
        for (i, l) in orig.iter().enumerate() {
            let t = l.trim_end();
            if t.len() != l.len() {
                let old = std::mem::replace(&mut lines[i], t.to_string());
                if base.is_none() || tokens(&lines.join("\n")) != base {
                    lines[i] = old;
                }
            }
        }
        let mut out = lines.join("\n");
        while out.ends_with('\n') {
            out.pop();
        }
        out.push('\n');
        return out;
    };
    let all = join(&formatted);
    if shape(&all).as_deref() == Some(want.as_str()) {
        return all;
    }
    // Line by line.
    let mut lines = orig.clone();
    for i in 0..lines.len() {
        if lines[i] == formatted[i] {
            continue;
        }
        let old = std::mem::replace(&mut lines[i], formatted[i].clone());
        if shape(&lines.join("\n")).as_deref() != Some(want.as_str()) {
            lines[i] = old;
        }
    }
    let joined = join(&lines);
    if shape(&joined).as_deref() == Some(want.as_str()) {
        joined
    } else {
        let mut out = lines.join("\n");
        out.push('\n');
        out
    }
}

fn collect(p: &Path, out: &mut Vec<PathBuf>) {
    if p.is_dir() {
        let mut es: Vec<PathBuf> = match std::fs::read_dir(p) {
            Ok(r) => r.filter_map(|e| e.ok().map(|e| e.path())).collect(),
            Err(_) => return,
        };
        es.sort();
        for e in es {
            let skip = e.file_name().is_some_and(|n| {
                n == "build" || n == "target" || n.to_string_lossy().starts_with('.')
            });
            if !skip {
                collect(&e, out);
            }
        }
    } else if p.extension().is_some_and(|x| x == "lee") {
        out.push(p.to_path_buf());
    }
}

pub fn main(args: &[String]) -> ExitCode {
    let check = args.iter().any(|a| a == "--check");
    let paths: Vec<PathBuf> = args
        .iter()
        .filter(|a| *a != "--check")
        .map(PathBuf::from)
        .collect();
    if let Some(a) = args.iter().find(|a| a.starts_with('-') && *a != "--check") {
        eprintln!("lee fmt: unknown option `{a}`\nusage: lee fmt [--check] [FILE|DIR...]");
        return ExitCode::from(2);
    }
    let mut files = Vec::new();
    if paths.is_empty() {
        match crate::project::find() {
            Some(Ok(p)) => {
                collect(&p.root.join("src"), &mut files);
                collect(&p.root.join("tests"), &mut files);
            }
            Some(Err(e)) => {
                eprintln!("lee fmt: {e}");
                return ExitCode::from(2);
            }
            None => {
                eprintln!("lee fmt: not in a project; give files or directories");
                return ExitCode::from(2);
            }
        }
    } else {
        for p in &paths {
            if !p.exists() {
                eprintln!("lee fmt: no such file or directory: {}", p.display());
                return ExitCode::from(2);
            }
            collect(p, &mut files);
        }
    }
    let mut changed = 0;
    for f in &files {
        let Ok(src) = std::fs::read_to_string(f) else {
            eprintln!("lee fmt: cannot read {}", f.display());
            return ExitCode::from(2);
        };
        let out = format(&src);
        if out == src {
            continue;
        }
        changed += 1;
        if check {
            println!("{}", f.display());
        } else if let Err(e) = std::fs::write(f, out) {
            eprintln!("lee fmt: cannot write {}: {e}", f.display());
            return ExitCode::from(2);
        }
    }
    if check && changed > 0 {
        eprintln!("lee fmt: {changed} file(s) would change (run `lee fmt`)");
        return ExitCode::from(1);
    }
    if !check && changed > 0 {
        println!("formatted {changed} of {} file(s)", files.len());
    }
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::format;

    #[test]
    fn spaces_added_never_removed() {
        assert_eq!(
            format("def f (n : Nat):Nat:=n+1\n"),
            "def f (n : Nat):Nat := n+1\n"
        );
        assert_eq!(
            format("def g : List Nat := [1,2,  3]\n"),
            "def g : List Nat := [1, 2,  3]\n"
        );
        // Aligned `:=` and comments stay aligned.
        let aligned = "def a    := 1   -- one\ndef bbbb := 2   -- two\n";
        assert_eq!(format(aligned), aligned);
    }

    #[test]
    fn strings_comments_and_brackets() {
        let s = "def s : String := \"a:=b,c\" -- x:=y,z\n";
        assert_eq!(format(s), s);
        let t = "theorem t (a b : Nat) (h : a = b) : b = a := by\n  rw [← h]\n";
        assert_eq!(format(t), t);
        let m = "macro \"total\" xs:term,* : term => `(List.foldl (· + ·) 0 [$xs])\n";
        assert_eq!(format(m), m);
    }

    #[test]
    fn blank_lines_and_end() {
        assert_eq!(
            format("def a := 1   \n\n\n\ndef b := 2\n\n\n"),
            "def a := 1\n\ndef b := 2\n"
        );
        assert_eq!(format("def a := 1"), "def a := 1\n");
        assert_eq!(format("def a := 1\r\n"), "def a := 1\n");
    }

    #[test]
    fn idempotent() {
        for src in [
            "def f (n : Nat):Nat:=n+1\n\n\n\ndef g := [1,2]\n",
            "theorem t : 1 = 1 := by\n  rfl\n",
        ] {
            let once = format(src);
            assert_eq!(format(&once), once);
        }
    }
}
