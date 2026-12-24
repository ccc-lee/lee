//! `lee lsp`: a language server on stdin/stdout.
//!
//! It checks a file when it is opened and when it is saved, and publishes
//! its errors as diagnostics (an empty list when the file checks): a
//! declaration that fails is skipped and the rest are still checked.
//! Hovering over a name shows its type, and on a tactic's line the goals
//! before it; go-to-definition finds where it is
//! declared. Edits are only recorded: checking a large file on every keystroke would
//! be too slow. JSON is parsed here, by hand, to keep `lee` free of
//! external dependencies.

use std::collections::HashMap;
use std::io::{self, BufRead, Write};
use std::process::ExitCode;

#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    pub fn get(&self, k: &str) -> Option<&Json> {
        match self {
            Json::Obj(fs) => fs.iter().find(|(n, _)| n == k).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn path(&self, ks: &[&str]) -> Option<&Json> {
        ks.iter().try_fold(self, |j, k| j.get(k))
    }

    pub fn write(&self) -> String {
        match self {
            Json::Null => "null".into(),
            Json::Bool(b) => b.to_string(),
            Json::Num(n) if n.fract() == 0.0 && n.abs() < 1e15 => format!("{}", *n as i64),
            Json::Num(n) => n.to_string(),
            Json::Str(s) => quote(s),
            Json::Arr(xs) => format!(
                "[{}]",
                xs.iter().map(Json::write).collect::<Vec<_>>().join(",")
            ),
            Json::Obj(fs) => format!(
                "{{{}}}",
                fs.iter()
                    .map(|(k, v)| format!("{}:{}", quote(k), v.write()))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
        }
    }
}

pub fn quote(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

pub fn parse(s: &str) -> Option<Json> {
    let cs: Vec<char> = s.chars().collect();
    let mut i = 0;
    let v = value(&cs, &mut i)?;
    ws(&cs, &mut i);
    (i == cs.len()).then_some(v)
}

fn ws(cs: &[char], i: &mut usize) {
    while *i < cs.len() && cs[*i].is_whitespace() {
        *i += 1;
    }
}

fn lit(cs: &[char], i: &mut usize, w: &str) -> bool {
    let n = w.chars().count();
    if cs.len() >= *i + n && cs[*i..*i + n].iter().copied().eq(w.chars()) {
        *i += n;
        true
    } else {
        false
    }
}

fn value(cs: &[char], i: &mut usize) -> Option<Json> {
    ws(cs, i);
    match *cs.get(*i)? {
        'n' => lit(cs, i, "null").then_some(Json::Null),
        't' => lit(cs, i, "true").then_some(Json::Bool(true)),
        'f' => lit(cs, i, "false").then_some(Json::Bool(false)),
        '"' => string(cs, i).map(Json::Str),
        '[' => {
            *i += 1;
            let mut xs = Vec::new();
            ws(cs, i);
            if cs.get(*i) == Some(&']') {
                *i += 1;
                return Some(Json::Arr(xs));
            }
            loop {
                xs.push(value(cs, i)?);
                ws(cs, i);
                match cs.get(*i)? {
                    ',' => *i += 1,
                    ']' => {
                        *i += 1;
                        return Some(Json::Arr(xs));
                    }
                    _ => return None,
                }
            }
        }
        '{' => {
            *i += 1;
            let mut fs = Vec::new();
            ws(cs, i);
            if cs.get(*i) == Some(&'}') {
                *i += 1;
                return Some(Json::Obj(fs));
            }
            loop {
                ws(cs, i);
                let k = string(cs, i)?;
                ws(cs, i);
                if cs.get(*i) != Some(&':') {
                    return None;
                }
                *i += 1;
                fs.push((k, value(cs, i)?));
                ws(cs, i);
                match cs.get(*i)? {
                    ',' => *i += 1,
                    '}' => {
                        *i += 1;
                        return Some(Json::Obj(fs));
                    }
                    _ => return None,
                }
            }
        }
        _ => {
            let start = *i;
            while *i < cs.len() && matches!(cs[*i], '-' | '+' | '.' | 'e' | 'E' | '0'..='9') {
                *i += 1;
            }
            cs[start..*i]
                .iter()
                .collect::<String>()
                .parse()
                .ok()
                .map(Json::Num)
        }
    }
}

fn string(cs: &[char], i: &mut usize) -> Option<String> {
    if cs.get(*i) != Some(&'"') {
        return None;
    }
    *i += 1;
    let mut o = String::new();
    loop {
        let c = *cs.get(*i)?;
        *i += 1;
        match c {
            '"' => return Some(o),
            '\\' => {
                let e = *cs.get(*i)?;
                *i += 1;
                match e {
                    'n' => o.push('\n'),
                    't' => o.push('\t'),
                    'r' => o.push('\r'),
                    'b' => o.push('\u{8}'),
                    'f' => o.push('\u{c}'),
                    'u' => {
                        let hex: String = cs.get(*i..*i + 4)?.iter().collect();
                        *i += 4;
                        let mut u = u32::from_str_radix(&hex, 16).ok()?;
                        // a surrogate pair
                        if (0xD800..0xDC00).contains(&u) && cs.get(*i) == Some(&'\\') {
                            let lo: String = cs.get(*i + 2..*i + 6)?.iter().collect();
                            let lo = u32::from_str_radix(&lo, 16).ok()?;
                            *i += 6;
                            u = 0x10000 + ((u - 0xD800) << 10) + (lo - 0xDC00);
                        }
                        o.push(char::from_u32(u).unwrap_or('\u{FFFD}'));
                    }
                    c => o.push(c),
                }
            }
            c => o.push(c),
        }
    }
}

/// `file:///a%20b/c.lee` → `/a b/c.lee`
fn uri_path(uri: &str) -> String {
    let p = uri.strip_prefix("file://").unwrap_or(uri);
    let b = p.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'%' && i + 2 < b.len() {
            if let Ok(v) = u8::from_str_radix(&p[i + 1..i + 3], 16) {
                out.push(v);
                i += 3;
                continue;
            }
        }
        out.push(b[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// Checks `text` as the file at `path`: its errors as (line, column)
/// counted from 1 and the message.
fn check(path: &str, text: &str) -> Vec<(u32, u32, String)> {
    let (path, text) = (path.to_string(), text.to_string());
    let r = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || {
            let mut el = lee_elab::Elaborator::new();
            el.elab_file_all(&path, &text)
                .into_iter()
                .map(|d| (d.pos.line, d.pos.col, d.msg))
                .collect()
        })
        .expect("spawn")
        .join();
    match r {
        Ok(d) => d,
        Err(_) => vec![(1, 1, "internal error: the checker panicked".into())],
    }
}

/// The name at a position (`line`, `ch` in UTF-16 units, from 0).
/// Keywords offered by completion.
const KEYWORDS: [&str; 24] = [
    "def",
    "theorem",
    "abbrev",
    "inductive",
    "structure",
    "class",
    "instance",
    "namespace",
    "section",
    "open",
    "import",
    "variable",
    "match",
    "with",
    "fun",
    "let",
    "have",
    "show",
    "if",
    "then",
    "else",
    "do",
    "where",
    "deriving",
];

/// The name being typed at the cursor (UTF-16 `ch` on `line`), up to the
/// cursor, and the UTF-16 column where it starts.
fn prefix_at(text: &str, line: usize, ch: usize) -> (String, usize) {
    let Some(l) = text.lines().nth(line) else {
        return (String::new(), ch);
    };
    let cs: Vec<char> = l.chars().collect();
    let (mut u, mut i) = (0, 0);
    while i < cs.len() && u + cs[i].len_utf16() <= ch {
        u += cs[i].len_utf16();
        i += 1;
    }
    let name = |c: char| c.is_alphanumeric() || "_.'!?".contains(c) || ('₀'..='₉').contains(&c);
    let mut a = i;
    let mut start = u;
    while a > 0 && name(cs[a - 1]) {
        a -= 1;
        start -= cs[a].len_utf16();
    }
    (cs[a..i].iter().collect(), start)
}

fn word_at(text: &str, line: usize, ch: usize) -> Option<String> {
    let l = text.lines().nth(line)?;
    let cs: Vec<char> = l.chars().collect();
    // the char index of the UTF-16 offset
    let mut u = 0;
    let mut i = 0;
    while i < cs.len() && u + cs[i].len_utf16() <= ch {
        u += cs[i].len_utf16();
        i += 1;
    }
    let name = |c: char| c.is_alphanumeric() || "_.'!?".contains(c) || ('₀'..='₉').contains(&c);
    if i >= cs.len() || !name(cs[i]) {
        return None;
    }
    let mut a = i;
    while a > 0 && name(cs[a - 1]) {
        a -= 1;
    }
    let mut b = i;
    while b < cs.len() && name(cs[b]) {
        b += 1;
    }
    let w: String = cs[a..b].iter().collect();
    let w = w.trim_matches('.').to_string();
    (!w.is_empty()).then_some(w)
}

/// Elaborates `text` as the file at `path`, then asks `f`.
fn with_elaborated<T: Send + 'static>(
    path: &str,
    text: &str,
    f: impl FnOnce(&lee_elab::Elaborator) -> Option<T> + Send + 'static,
) -> Option<T> {
    let (path, text) = (path.to_string(), text.to_string());
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || {
            let mut el = lee_elab::Elaborator::new();
            let _ = el.elab_file_all(&path, &text);
            f(&el)
        })
        .expect("spawn")
        .join()
        .ok()
        .flatten()
}

/// `with_elaborated`, recording the goals before each tactic.
fn with_elaborated_goals<T: Send + 'static>(
    path: &str,
    text: &str,
    f: impl FnOnce(&lee_elab::Elaborator) -> Option<T> + Send + 'static,
) -> Option<T> {
    let (path, text) = (path.to_string(), text.to_string());
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || {
            let mut el = lee_elab::Elaborator::new();
            el.record_goals();
            let _ = el.elab_file_all(&path, &text);
            f(&el)
        })
        .expect("spawn")
        .join()
        .ok()
        .flatten()
}

/// `/a b/c.lee` → `file:///a%20b/c.lee`
fn path_uri(path: &str) -> String {
    let abs = std::fs::canonicalize(path)
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|_| path.to_string());
    let mut out = String::from("file://");
    for b in abs.bytes() {
        if b.is_ascii_alphanumeric() || b"/-_.~".contains(&b) {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

fn diagnostics(uri: &str, text: &str) -> Json {
    let items = check(&uri_path(uri), text)
        .into_iter()
        .map(|(line, col, msg)| {
            let l = line.saturating_sub(1);
            let c = col.saturating_sub(1);
            let len = text
                .lines()
                .nth(l as usize)
                .map_or(0, |s| s.encode_utf16().count()) as u32;
            let pos = |c: u32| {
                Json::Obj(vec![
                    ("line".into(), Json::Num(l as f64)),
                    ("character".into(), Json::Num(c as f64)),
                ])
            };
            Json::Obj(vec![
                (
                    "range".into(),
                    Json::Obj(vec![
                        ("start".into(), pos(c)),
                        ("end".into(), pos(len.max(c + 1))),
                    ]),
                ),
                ("severity".into(), Json::Num(1.0)),
                ("source".into(), Json::Str("lee".into())),
                ("message".into(), Json::Str(msg)),
            ])
        })
        .collect();
    notification(
        "textDocument/publishDiagnostics",
        Json::Obj(vec![
            ("uri".into(), Json::Str(uri.into())),
            ("diagnostics".into(), Json::Arr(items)),
        ]),
    )
}

fn notification(method: &str, params: Json) -> Json {
    Json::Obj(vec![
        ("jsonrpc".into(), Json::Str("2.0".into())),
        ("method".into(), Json::Str(method.into())),
        ("params".into(), params),
    ])
}

fn response(id: &Json, result: Json) -> Json {
    Json::Obj(vec![
        ("jsonrpc".into(), Json::Str("2.0".into())),
        ("id".into(), id.clone()),
        ("result".into(), result),
    ])
}

fn send(out: &mut impl Write, msg: &Json) -> io::Result<()> {
    let body = msg.write();
    write!(out, "Content-Length: {}\r\n\r\n{body}", body.len())?;
    out.flush()
}

/// One message: `None` at the end of the input.
fn receive(r: &mut impl BufRead) -> io::Result<Option<String>> {
    let mut len = None;
    loop {
        let mut line = String::new();
        if r.read_line(&mut line)? == 0 {
            return Ok(None);
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some(v) = line.strip_prefix("Content-Length:") {
            len = v.trim().parse::<usize>().ok();
        }
    }
    let Some(n) = len else {
        return Err(io::Error::other("a message without Content-Length"));
    };
    let mut buf = vec![0; n];
    r.read_exact(&mut buf)?;
    Ok(Some(String::from_utf8_lossy(&buf).into_owned()))
}

pub fn serve() -> ExitCode {
    match serve_io(&mut io::stdin().lock(), &mut io::stdout().lock()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("lee lsp: {e}");
            ExitCode::from(1)
        }
    }
}

/// Serves until `exit`; whether `shutdown` came first.
fn serve_io(r: &mut impl BufRead, out: &mut impl Write) -> io::Result<bool> {
    let mut docs: HashMap<String, String> = HashMap::new();
    let mut shut = false;
    while let Some(body) = receive(r)? {
        let Some(msg) = parse(&body) else {
            eprintln!("lee lsp: a message that is not JSON");
            continue;
        };
        let method = msg.get("method").and_then(Json::str).unwrap_or("");
        let id = msg.get("id");
        let params = msg.get("params").cloned().unwrap_or(Json::Null);
        let uri = params
            .path(&["textDocument", "uri"])
            .and_then(Json::str)
            .map(str::to_string);
        match method {
            "initialize" => {
                let caps = Json::Obj(vec![
                    (
                        "textDocumentSync".into(),
                        Json::Obj(vec![
                            ("openClose".into(), Json::Bool(true)),
                            ("change".into(), Json::Num(1.0)),
                            (
                                "save".into(),
                                Json::Obj(vec![("includeText".into(), Json::Bool(false))]),
                            ),
                        ]),
                    ),
                    ("hoverProvider".into(), Json::Bool(true)),
                    ("definitionProvider".into(), Json::Bool(true)),
                    (
                        "completionProvider".into(),
                        Json::Obj(vec![(
                            "triggerCharacters".into(),
                            Json::Arr(vec![Json::Str(".".into())]),
                        )]),
                    ),
                ]);
                let info = Json::Obj(vec![
                    ("name".into(), Json::Str("lee".into())),
                    (
                        "version".into(),
                        Json::Str(env!("CARGO_PKG_VERSION").into()),
                    ),
                ]);
                let result = Json::Obj(vec![
                    ("capabilities".into(), caps),
                    ("serverInfo".into(), info),
                ]);
                send(out, &response(id.unwrap_or(&Json::Null), result))?;
            }
            "textDocument/didOpen" => {
                let text = params
                    .path(&["textDocument", "text"])
                    .and_then(Json::str)
                    .unwrap_or("");
                if let Some(u) = uri {
                    send(out, &diagnostics(&u, text))?;
                    docs.insert(u, text.to_string());
                }
            }
            "textDocument/didChange" => {
                let last = match params.get("contentChanges") {
                    Some(Json::Arr(cs)) => {
                        cs.last().and_then(|c| c.get("text")).and_then(Json::str)
                    }
                    _ => None,
                };
                if let (Some(u), Some(t)) = (uri, last) {
                    docs.insert(u, t.to_string());
                }
            }
            "textDocument/didSave" => {
                if let Some(u) = uri {
                    let text = match docs.get(&u) {
                        Some(t) => t.clone(),
                        None => std::fs::read_to_string(uri_path(&u)).unwrap_or_default(),
                    };
                    send(out, &diagnostics(&u, &text))?;
                }
            }
            "textDocument/didClose" => {
                if let Some(u) = uri {
                    docs.remove(&u);
                    let p = Json::Obj(vec![
                        ("uri".into(), Json::Str(u)),
                        ("diagnostics".into(), Json::Arr(vec![])),
                    ]);
                    send(out, &notification("textDocument/publishDiagnostics", p))?;
                }
            }
            "textDocument/hover" => {
                let pos = |k: &str| match params.path(&["position", k]) {
                    Some(Json::Num(n)) => *n as usize,
                    _ => 0,
                };
                let found = uri.as_ref().and_then(|u| {
                    let text = docs.get(u)?;
                    let line = pos("line");
                    let w = word_at(text, line, pos("character"));
                    with_elaborated_goals(&uri_path(u), text, move |el| {
                        // In a proof: the goals before this line's tactic;
                        // and the name under the cursor.
                        let goals = el.goals_at(line as u32 + 1).map(|g| {
                            match el.goals_after(line as u32 + 1) {
                                Some(a) => format!("{g}\n\nafter:\n{a}"),
                                None => g,
                            }
                        });
                        let name = w.and_then(|w| {
                            // A local of the proof first, then a global.
                            let local = if goals.is_none() {
                                el.local_at(line as u32 + 1, &w)
                            } else {
                                None
                            };
                            local.or_else(|| el.describe(&w))
                        });
                        match (goals, name) {
                            (None, None) => None,
                            (g, n) => Some(
                                [g, n]
                                    .into_iter()
                                    .flatten()
                                    .collect::<Vec<_>>()
                                    .join("\n\n"),
                            ),
                        }
                    })
                });
                let result = match found {
                    Some(d) => Json::Obj(vec![(
                        "contents".into(),
                        Json::Obj(vec![
                            ("kind".into(), Json::Str("markdown".into())),
                            ("value".into(), Json::Str(format!("```lee\n{d}\n```"))),
                        ]),
                    )]),
                    None => Json::Null,
                };
                send(out, &response(id.unwrap_or(&Json::Null), result))?;
            }
            "textDocument/completion" => {
                let pos = |k: &str| match params.path(&["position", k]) {
                    Some(Json::Num(n)) => *n as usize,
                    _ => 0,
                };
                let (line, ch) = (pos("line"), pos("character"));
                let items = uri.as_ref().and_then(|u| {
                    let text = docs.get(u)?;
                    let (prefix, start) = prefix_at(text, line, ch);
                    // Elaborate without the line being typed, which may not
                    // parse yet.
                    let without: String = text
                        .lines()
                        .enumerate()
                        .map(|(i, l)| if i == line { "" } else { l })
                        .collect::<Vec<_>>()
                        .join("\n");
                    let p = prefix.clone();
                    let found = with_elaborated(&uri_path(u), &without, move |el| {
                        Some(el.complete(&p, 100))
                    })?;
                    let range = Json::Obj(vec![
                        (
                            "start".into(),
                            Json::Obj(vec![
                                ("line".into(), Json::Num(line as f64)),
                                ("character".into(), Json::Num(start as f64)),
                            ]),
                        ),
                        (
                            "end".into(),
                            Json::Obj(vec![
                                ("line".into(), Json::Num(line as f64)),
                                ("character".into(), Json::Num(ch as f64)),
                            ]),
                        ),
                    ]);
                    let mut items: Vec<Json> = found
                        .into_iter()
                        .map(|(insert, kind, ty)| {
                            // LSP kinds: 3 function, 7 class, 4 constructor, 21 constant.
                            let k = match kind {
                                "inductive" => 7.0,
                                "constructor" => 4.0,
                                "theorem" | "axiom" => 21.0,
                                _ => 3.0,
                            };
                            Json::Obj(vec![
                                ("label".into(), Json::Str(insert.clone())),
                                ("kind".into(), Json::Num(k)),
                                ("detail".into(), Json::Str(format!("{kind} : {ty}"))),
                                ("filterText".into(), Json::Str(insert.clone())),
                                (
                                    "textEdit".into(),
                                    Json::Obj(vec![
                                        ("range".into(), range.clone()),
                                        ("newText".into(), Json::Str(insert)),
                                    ]),
                                ),
                            ])
                        })
                        .collect();
                    for kw in KEYWORDS {
                        if !prefix.is_empty() && kw.starts_with(prefix.as_str()) {
                            items.push(Json::Obj(vec![
                                ("label".into(), Json::Str(kw.to_string())),
                                ("kind".into(), Json::Num(14.0)),
                            ]));
                        }
                    }
                    Some(items)
                });
                send(
                    out,
                    &response(
                        id.unwrap_or(&Json::Null),
                        Json::Arr(items.unwrap_or_default()),
                    ),
                )?;
            }
            "textDocument/definition" => {
                let pos = |k: &str| match params.path(&["position", k]) {
                    Some(Json::Num(n)) => *n as usize,
                    _ => 0,
                };
                let found = uri.as_ref().and_then(|u| {
                    let text = docs.get(u)?;
                    let w = word_at(text, pos("line"), pos("character"))?;
                    let here = uri_path(u);
                    with_elaborated(&here, text, move |el| el.locate(&w))
                });
                let result = match found {
                    Some((file, p)) => {
                        let at = Json::Obj(vec![
                            ("line".into(), Json::Num(p.line.saturating_sub(1) as f64)),
                            (
                                "character".into(),
                                Json::Num(p.col.saturating_sub(1) as f64),
                            ),
                        ]);
                        Json::Obj(vec![
                            ("uri".into(), Json::Str(path_uri(&file))),
                            (
                                "range".into(),
                                Json::Obj(vec![("start".into(), at.clone()), ("end".into(), at)]),
                            ),
                        ])
                    }
                    None => Json::Null,
                };
                send(out, &response(id.unwrap_or(&Json::Null), result))?;
            }
            "shutdown" => {
                shut = true;
                send(out, &response(id.unwrap_or(&Json::Null), Json::Null))?;
            }
            "exit" => return Ok(shut),
            _ => {
                // An unknown request gets an error; unknown notifications
                // (`initialized`, `$/…`) are ignored.
                if let Some(id) = id {
                    let e = Json::Obj(vec![
                        ("jsonrpc".into(), Json::Str("2.0".into())),
                        ("id".into(), id.clone()),
                        (
                            "error".into(),
                            Json::Obj(vec![
                                ("code".into(), Json::Num(-32601.0)),
                                (
                                    "message".into(),
                                    Json::Str(format!("unsupported method `{method}`")),
                                ),
                            ]),
                        ),
                    ]);
                    send(out, &e)?;
                }
            }
        }
    }
    Ok(shut)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_round_trip() {
        let s = r#"{"a":[1,2.5,-3],"b":"x\"y\né😀","c":{"d":null,"e":true}}"#;
        let j = parse(s).unwrap();
        assert_eq!(j.path(&["c", "e"]), Some(&Json::Bool(true)));
        assert_eq!(j.get("b").and_then(Json::str), Some("x\"y\né😀"));
        assert_eq!(parse(&j.write()), Some(j));
        assert_eq!(parse("{\"a\":}"), None);
    }

    #[test]
    fn words() {
        assert_eq!(
            word_at("x := List.map f", 0, 7).as_deref(),
            Some("List.map")
        );
        assert_eq!(word_at("a ⊕ h₁.symm", 0, 5).as_deref(), Some("h₁.symm"));
        assert_eq!(word_at("a + b", 0, 2), None);
    }

    #[test]
    fn uri_decoding() {
        assert_eq!(uri_path("file:///a%20b/c.lee"), "/a b/c.lee");
    }
}
