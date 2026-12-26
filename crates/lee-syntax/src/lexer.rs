//! The lexer. Tokens carry their line and column: the parser uses columns
//! for layout (declarations start at column 1; match arms and `do` blocks
//! line up).

use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

impl fmt::Display for Pos {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Ident(String),
    Num(String),
    /// A decimal literal `m.fe±x`: the digits as a natural number and the
    /// power of ten, `mantissa × 10^(-exp)` when `neg`, else `× 10^exp`.
    Sci(String, bool, String),
    Str(String),
    Char(char),
    Sym(&'static str),
    /// `.{` right after an identifier: explicit universes.
    DotBrace,
    Eof,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub pos: Pos,
    /// The token is directly preceded by whitespace (or starts the file).
    pub space_before: bool,
    /// A `«…»` name: never a keyword (`def «open»`).
    pub quoted: bool,
}

#[derive(Debug, Clone)]
pub struct LexError {
    pub pos: Pos,
    pub msg: String,
}

/// Longest first.
const SYMS: &[&str] = &[
    "<;>", "<$>", "<<<", ">>>", "&&&", "|||", "^^^", "...", ":=", "=>", "->", "<-", "<|", "|>",
    ">>=", "`(", "//", "==", "!=", "<=", ">=", "&&", "||", "++", "::", "..", "⟨", "⟩", "(", ")",
    "{", "}", "[", "]", ",", ":", ";", "|", ".", "@", "_", "+", "-", "*", "/", "%", "^", "<", ">",
    "=", "!", "→", "←", "↔", "∧", "∨", "¬", "≠", "≤", "≥", "×", "∘", "∀", "∃", "λ", "▸", "$", "#",
    "·", "?", "&", "∈", "∉", "⊢",
];

pub const KEYWORDS: &[&str] = &[
    "def",
    "theorem",
    "abbrev",
    "partial",
    "axiom",
    "inductive",
    "structure",
    "class",
    "instance",
    "where",
    "with",
    "termination_by",
    "decreasing_by",
    "requires",
    "ensures",
    "ensures_by",
    "match",
    "fun",
    "let",
    "in",
    "if",
    "then",
    "else",
    "do",
    "return",
    "break",
    "continue",
    "namespace",
    "section",
    "end",
    "open",
    "export",
    "import",
    "universe",
    "mutual",
    "unfolding",
    "Type",
    "Prop",
    "Sort",
    "by",
    "have",
    "show",
    "from",
    "extends",
    "deriving",
    "private",
    "protected",
    "noncomputable",
    "for",
    "unless",
    "mut",
    "variable",
    "opaque",
    "example",
];

fn is_ident_start(c: char) -> bool {
    c.is_alphabetic() && !"λΠΣ".contains(c) || c == '_' || ('α'..='ω').contains(&c) && c != 'λ'
}
fn is_ident_rest(c: char) -> bool {
    is_ident_start(c)
        || c.is_ascii_digit()
        || c == '\''
        || c == '!'
        || c == '?'
        || ('₀'..='₉').contains(&c)
}

pub fn lex(src: &str) -> Result<Vec<Token>, LexError> {
    let cs: Vec<char> = src.chars().collect();
    let mut out = Vec::new();
    let (mut i, mut line, mut col) = (0usize, 1u32, 1u32);
    let mut space = true;
    let mut quoted = false;
    macro_rules! bump {
        () => {{
            if cs[i] == '\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
            i += 1;
        }};
    }
    while i < cs.len() {
        let c = cs[i];
        let pos = Pos { line, col };
        if c.is_whitespace() {
            bump!();
            space = true;
            continue;
        }
        if c == '-' && cs.get(i + 1) == Some(&'-') {
            while i < cs.len() && cs[i] != '\n' {
                bump!();
            }
            space = true;
            continue;
        }
        if c == '/' && cs.get(i + 1) == Some(&'-') {
            let mut depth = 0;
            loop {
                if i >= cs.len() {
                    return Err(LexError {
                        pos,
                        msg: "unterminated comment".into(),
                    });
                }
                if cs[i] == '/' && cs.get(i + 1) == Some(&'-') {
                    depth += 1;
                    bump!();
                    bump!();
                } else if cs[i] == '-' && cs.get(i + 1) == Some(&'/') {
                    depth -= 1;
                    bump!();
                    bump!();
                    if depth == 0 {
                        break;
                    }
                } else {
                    bump!();
                }
            }
            space = true;
            continue;
        }
        let tok = if c.is_ascii_digit() {
            let mut s = String::new();
            let radix_lit =
                c == '0' && matches!(cs.get(i + 1), Some('x' | 'X' | 'b' | 'B' | 'o' | 'O'));
            if radix_lit {
                let radix = match cs[i + 1] {
                    'x' | 'X' => 16,
                    'o' | 'O' => 8,
                    _ => 2,
                };
                bump!();
                bump!();
                let mut digits = String::new();
                while i < cs.len() && (cs[i].is_digit(radix) || cs[i] == '_') {
                    if cs[i] != '_' {
                        digits.push(cs[i]);
                    }
                    bump!();
                }
                if digits.is_empty() {
                    return Err(LexError {
                        pos,
                        msg: "expected digits".into(),
                    });
                }
                s = to_decimal(&digits, radix);
            } else {
                while i < cs.len() && (cs[i].is_ascii_digit() || cs[i] == '_') {
                    if cs[i] != '_' {
                        s.push(cs[i]);
                    }
                    bump!();
                }
            }
            // A fraction or an exponent makes a decimal literal, except right
            // after a `.` (`p.1.2` is two projections).
            let after_dot = radix_lit
                || matches!(
                    out.last(),
                    Some(Token {
                        tok: Tok::Sym("."),
                        ..
                    })
                );
            let digit_at = |k: usize| cs.get(k).is_some_and(|c| c.is_ascii_digit());
            let mut frac = String::new();
            let mut exp: i64 = 0;
            let mut sci = false;
            if !after_dot && cs.get(i) == Some(&'.') && digit_at(i + 1) {
                sci = true;
                bump!();
                while i < cs.len() && (cs[i].is_ascii_digit() || cs[i] == '_') {
                    if cs[i] != '_' {
                        frac.push(cs[i]);
                    }
                    bump!();
                }
            }
            if !after_dot && matches!(cs.get(i), Some('e') | Some('E')) {
                let signed = matches!(cs.get(i + 1), Some('+') | Some('-'));
                let start = if signed { i + 2 } else { i + 1 };
                if digit_at(start) {
                    sci = true;
                    let minus = cs.get(i + 1) == Some(&'-');
                    while i < start {
                        bump!();
                    }
                    let mut x = String::new();
                    while i < cs.len() && cs[i].is_ascii_digit() {
                        x.push(cs[i]);
                        bump!();
                    }
                    let x: i64 = x.parse().map_err(|_| LexError {
                        pos,
                        msg: "exponent too large".into(),
                    })?;
                    exp = if minus { -x } else { x };
                }
            }
            if sci {
                let e = exp - frac.len() as i64;
                s.push_str(&frac);
                let m = s.trim_start_matches('0');
                let m = if m.is_empty() { "0" } else { m };
                Tok::Sci(m.to_string(), e < 0, e.unsigned_abs().to_string())
            } else {
                Tok::Num(s)
            }
        } else if c == '"' {
            bump!();
            let mut s = String::new();
            // After `s!`: the depth of `{…}`. Inside braces a `"` starts a
            // string literal of the interpolated term, kept as written.
            let interp = matches!(out.last(), Some(Token { tok: Tok::Ident(w), .. }) if w == "s!");
            let mut depth = 0u32;
            loop {
                if i >= cs.len() {
                    return Err(LexError {
                        pos,
                        msg: if depth > 0 {
                            "unterminated `{` in the string (write `\\{` for a brace)".into()
                        } else {
                            "unterminated string".into()
                        },
                    });
                }
                let d = cs[i];
                if d == '"' && depth > 0 {
                    s.push('"');
                    bump!();
                    loop {
                        if i >= cs.len() {
                            return Err(LexError {
                                pos,
                                msg: "unterminated `{` in the string (write `\\{` for a brace)"
                                    .into(),
                            });
                        }
                        let e = cs[i];
                        s.push(e);
                        bump!();
                        if e == '\\' && i < cs.len() {
                            s.push(cs[i]);
                            bump!();
                        } else if e == '"' {
                            break;
                        }
                    }
                    continue;
                }
                if d == '"' {
                    bump!();
                    break;
                }
                if interp && d == '{' {
                    depth += 1;
                } else if interp && d == '}' && depth > 0 {
                    depth -= 1;
                }
                if d == '\\' && depth > 0 && cs.get(i + 1) == Some(&'"') {
                    // The older `\"` for a quote inside `{…}`.
                    s.push('"');
                    bump!();
                    bump!();
                    continue;
                }
                if d == '\\' {
                    bump!();
                    let e = *cs.get(i).ok_or(LexError {
                        pos,
                        msg: "unterminated string".into(),
                    })?;
                    // After `s!` the text stays as written: the parser
                    // splits out `{…}` and then unescapes (`\{` is a brace).
                    let (c, n) = if interp && e == '{' {
                        ('{', 1)
                    } else {
                        escape_at(&cs, i).ok_or(LexError {
                            pos: Pos { line, col },
                            msg: format!("unknown escape `\\{e}`"),
                        })?
                    };
                    if interp {
                        s.push('\\');
                        for k in 0..n {
                            s.push(cs[i + k]);
                        }
                    } else {
                        s.push(c);
                    }
                    for _ in 0..n {
                        bump!();
                    }
                } else {
                    s.push(d);
                    bump!();
                }
            }
            Tok::Str(s)
        } else if c == '\'' && i + 2 < cs.len() && (cs[i + 2] == '\'' || cs[i + 1] == '\\') {
            bump!();
            let ch = if cs[i] == '\\' {
                bump!();
                let e = cs[i];
                let (c, n) = escape_at(&cs, i).ok_or(LexError {
                    pos,
                    msg: format!("unknown escape `\\{e}`"),
                })?;
                for _ in 1..n {
                    bump!();
                }
                c
            } else {
                cs[i]
            };
            bump!();
            if cs.get(i) != Some(&'\'') {
                return Err(LexError {
                    pos,
                    msg: "unterminated character".into(),
                });
            }
            bump!();
            Tok::Char(ch)
        } else if c == '«' {
            quoted = true;
            bump!();
            let mut s = String::new();
            while i < cs.len() && cs[i] != '»' {
                s.push(cs[i]);
                bump!();
            }
            if i >= cs.len() {
                return Err(LexError {
                    pos,
                    msg: "unterminated `«`".into(),
                });
            }
            bump!();
            Tok::Ident(s)
        } else if is_ident_start(c) {
            let mut s = String::new();
            loop {
                while i < cs.len() && is_ident_rest(cs[i]) {
                    s.push(cs[i]);
                    bump!();
                }
                if i + 1 < cs.len() && cs[i] == '.' && is_ident_start(cs[i + 1]) {
                    s.push('.');
                    bump!();
                    continue;
                }
                // `Sqlite.«open»`: a quoted last part.
                if i + 1 < cs.len() && cs[i] == '.' && cs[i + 1] == '«' {
                    if let Some(end) = cs[i + 2..].iter().position(|&c| c == '»') {
                        s.push('.');
                        bump!();
                        bump!();
                        for _ in 0..end {
                            s.push(cs[i]);
                            bump!();
                        }
                        bump!();
                        break;
                    }
                }
                break;
            }
            let t = Tok::Ident(s);
            out.push(Token {
                tok: t,
                pos,
                space_before: space,
                quoted: false,
            });
            space = false;
            if i + 1 < cs.len() && cs[i] == '.' && cs[i + 1] == '{' {
                let p2 = Pos { line, col };
                bump!();
                bump!();
                out.push(Token {
                    tok: Tok::DotBrace,
                    pos: p2,
                    space_before: false,
                    quoted: false,
                });
            }
            continue;
        } else {
            let rest: String = cs[i..cs.len().min(i + 3)].iter().collect();
            let long: String = cs[i..cs.len().min(i + 8)].iter().collect();
            let builtin = SYMS.iter().find(|s| rest.starts_with(**s)).copied();
            // A user operator wins when it is longer than the built-in one.
            let user = crate::notation::longest_prefix(&long)
                .filter(|u| builtin.is_none_or(|b| u.chars().count() > b.chars().count()));
            match user.or(builtin).as_ref() {
                Some(s) => {
                    for _ in 0..s.chars().count() {
                        bump!();
                    }
                    Tok::Sym(s)
                }
                None => {
                    return Err(LexError {
                        pos,
                        msg: format!("unexpected character `{c}`"),
                    })
                }
            }
        };
        out.push(Token {
            tok,
            pos,
            space_before: space,
            quoted: std::mem::take(&mut quoted),
        });
        space = false;
    }
    out.push(Token {
        tok: Tok::Eof,
        pos: Pos { line, col },
        space_before: true,
        quoted: false,
    });
    Ok(out)
}

/// The escape whose letter is at `cs[i]` (after the backslash): the
/// character and how many characters it takes. `\xHH` (two hex digits,
/// below 0x80) and `\u{H…}` (a Unicode scalar value) as in Lean.
pub fn escape_at(cs: &[char], i: usize) -> Option<(char, usize)> {
    match cs.get(i)? {
        'x' => {
            let h: String = cs.get(i + 1..i + 3)?.iter().collect();
            let v = u32::from_str_radix(&h, 16).ok()?;
            if h.len() != 2 || v >= 0x80 {
                return None;
            }
            Some((char::from_u32(v)?, 3))
        }
        'u' => {
            if cs.get(i + 1) != Some(&'{') {
                return None;
            }
            let mut j = i + 2;
            let mut h = String::new();
            while let Some(c) = cs.get(j) {
                if *c == '}' {
                    break;
                }
                h.push(*c);
                j += 1;
            }
            if cs.get(j) != Some(&'}') || h.is_empty() || h.len() > 6 {
                return None;
            }
            let v = u32::from_str_radix(&h, 16).ok()?;
            Some((char::from_u32(v)?, j + 1 - i))
        }
        e => Some((unescape(*e)?, 1)),
    }
}

fn unescape(e: char) -> Option<char> {
    Some(match e {
        'n' => '\n',
        't' => '\t',
        'r' => '\r',
        '0' => '\0',
        '\\' => '\\',
        '"' => '"',
        '\'' => '\'',
        _ => return None,
    })
}

fn to_decimal(digits: &str, radix: u32) -> String {
    // Repeated multiply-add on a decimal digit vector, to avoid a bignum here.
    let mut dec: Vec<u32> = vec![0]; // little endian base 10
    for d in digits.chars() {
        let v = d.to_digit(radix).unwrap();
        let mut carry = v;
        for x in dec.iter_mut() {
            let t = *x * radix + carry;
            *x = t % 10;
            carry = t / 10;
        }
        while carry > 0 {
            dec.push(carry % 10);
            carry /= 10;
        }
    }
    while dec.len() > 1 && *dec.last().unwrap() == 0 {
        dec.pop();
    }
    dec.iter()
        .rev()
        .map(|d| char::from_digit(*d, 10).unwrap())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(s: &str) -> Vec<Tok> {
        lex(s).unwrap().into_iter().map(|t| t.tok).collect()
    }

    #[test]
    fn basics() {
        assert_eq!(
            toks("def f (x : Nat) : Nat := x + 0x1F -- c\n"),
            vec![
                Tok::Ident("def".into()),
                Tok::Ident("f".into()),
                Tok::Sym("("),
                Tok::Ident("x".into()),
                Tok::Sym(":"),
                Tok::Ident("Nat".into()),
                Tok::Sym(")"),
                Tok::Sym(":"),
                Tok::Ident("Nat".into()),
                Tok::Sym(":="),
                Tok::Ident("x".into()),
                Tok::Sym("+"),
                Tok::Num("31".into()),
                Tok::Eof
            ]
        );
        assert_eq!(
            toks("\"a\\nb\" 'c' '\\n'"),
            vec![
                Tok::Str("a\nb".into()),
                Tok::Char('c'),
                Tok::Char('\n'),
                Tok::Eof
            ]
        );
        assert_eq!(
            toks("List.{u} x.1 α'"),
            vec![
                Tok::Ident("List".into()),
                Tok::DotBrace,
                Tok::Ident("u".into()),
                Tok::Sym("}"),
                Tok::Ident("x".into()),
                Tok::Sym("."),
                Tok::Num("1".into()),
                Tok::Ident("α'".into()),
                Tok::Eof
            ]
        );
        assert_eq!(
            toks("/- a /- b -/ -/ x"),
            vec![Tok::Ident("x".into()), Tok::Eof]
        );
    }
}
