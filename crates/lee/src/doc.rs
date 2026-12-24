//! `lee doc`: HTML documentation of a project (or a file): for every
//! module, the declarations it adds, with their types and doc comments
//! (`/-- ... -/` before a declaration, `/-! ... -/` for the module). Written
//! to `build/doc/` (or `-o DIR`); `--open` opens it in the browser.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

struct Item {
    name: String,
    kind: &'static str,
    ty: String,
    doc: String,
    line: u32,
    /// Constructors of an inductive type: name and type.
    ctors: Vec<(String, String)>,
}

fn esc(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

/// Markdown, a little: paragraphs, ``` blocks, `code`, **bold**.
fn markdown(s: &str) -> String {
    let mut out = String::new();
    let mut para: Vec<String> = Vec::new();
    let mut code: Option<Vec<String>> = None;
    let inline = |t: &str| {
        let mut r = String::new();
        for (i, part) in esc(t).split('`').enumerate() {
            if i % 2 == 1 {
                r.push_str(&format!("<code>{part}</code>"));
            } else {
                let mut bold = false;
                for (j, b) in part.split("**").enumerate() {
                    if j > 0 {
                        r.push_str(if bold { "</strong>" } else { "<strong>" });
                        bold = !bold;
                    }
                    r.push_str(b);
                }
                if bold {
                    r.push_str("</strong>");
                }
            }
        }
        r
    };
    let flush = |para: &mut Vec<String>, out: &mut String| {
        if !para.is_empty() {
            out.push_str(&format!("<p>{}</p>\n", inline(&para.join(" "))));
            para.clear();
        }
    };
    for l in s.lines() {
        if l.trim_start().starts_with("```") {
            match code.take() {
                Some(c) => {
                    out.push_str(&format!("<pre><code>{}</code></pre>\n", esc(&c.join("\n"))))
                }
                None => {
                    flush(&mut para, &mut out);
                    code = Some(Vec::new());
                }
            }
        } else if let Some(c) = code.as_mut() {
            c.push(l.to_string());
        } else if l.trim().is_empty() {
            flush(&mut para, &mut out);
        } else {
            para.push(l.trim().to_string());
        }
    }
    if let Some(c) = code {
        out.push_str(&format!("<pre><code>{}</code></pre>\n", esc(&c.join("\n"))));
    }
    flush(&mut para, &mut out);
    out
}

/// The text of a comment, without its delimiters and common indentation.
fn comment_body(lines: &[&str]) -> String {
    let text = lines.join("\n");
    let t = text.trim();
    let t = t
        .trim_start_matches("/--")
        .trim_start_matches("/-!")
        .trim_end_matches("-/");
    let ls: Vec<&str> = t.lines().collect();
    let indent = ls
        .iter()
        .skip(1)
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.len() - l.trim_start().len())
        .min()
        .unwrap_or(0);
    ls.iter()
        .enumerate()
        .map(|(i, l)| {
            if i == 0 {
                l.trim()
            } else {
                l.get(indent..).unwrap_or(l.trim())
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
        .trim()
        .to_string()
}

/// The `/-- ... -/` right before line `line` (from 1), past attributes.
fn doc_before(lines: &[&str], line: u32) -> String {
    let mut i = line as usize - 1;
    while i > 0 && lines[i - 1].trim_start().starts_with("@[") {
        i -= 1;
    }
    if i > 0 && is_line_comment(lines[i - 1]) {
        let end = i;
        while i > 0 && is_line_comment(lines[i - 1]) {
            i -= 1;
        }
        return line_comments(&lines[i..end]);
    }
    if i == 0 || !lines[i - 1].trim_end().ends_with("-/") {
        return String::new();
    }
    let end = i;
    let mut j = i;
    while j > 0 {
        j -= 1;
        if lines[j].trim_start().starts_with("/--") {
            return comment_body(&lines[j..end]);
        }
        if lines[j].trim_start().starts_with("/-") {
            return String::new();
        }
    }
    String::new()
}

/// A `--` comment line (not a `-- sem:` or `-- expect:` test line).
fn is_line_comment(l: &str) -> bool {
    let t = l.trim_start();
    t.starts_with("--") && !t.starts_with("-- expect:") && !t.starts_with("-- sem:")
}

/// The text of `--` comment lines.
fn line_comments(lines: &[&str]) -> String {
    lines
        .iter()
        .map(|l| {
            let t = l.trim_start().trim_start_matches("--");
            t.strip_prefix(' ').unwrap_or(t)
        })
        .collect::<Vec<_>>()
        .join("\n")
        .trim()
        .to_string()
}

/// The module comment: the first `/-! ... -/`, or else the `--` lines that
/// open the file.
fn module_doc(lines: &[&str]) -> String {
    let Some(a) = lines.iter().position(|l| l.trim_start().starts_with("/-!")) else {
        let n = lines.iter().take_while(|l| is_line_comment(l)).count();
        return line_comments(&lines[..n]);
    };
    let b = (a..lines.len())
        .find(|&k| lines[k].trim_end().ends_with("-/"))
        .unwrap_or(lines.len() - 1);
    comment_body(&lines[a..=b])
}

/// Generated declarations, not documented on their own.
fn generated(name: &str) -> bool {
    let last = name.rsplit('.').next().unwrap_or(name);
    last.starts_with('_')
        || last.starts_with("match_")
        || name.contains("._")
        || [
            "rec",
            "recOn",
            "casesOn",
            "brecOn",
            "below",
            "ibelow",
            "binductionOn",
            "noConfusion",
            "noConfusionType",
            "eq_def",
            "sizeOf_spec",
            "mk.injEq",
            "injEq",
            "inj",
        ]
        .contains(&last)
}

const CSS: &str = r#"
:root { --bg:#fff; --fg:#1d1d1f; --muted:#6e6e73; --line:#e5e5ea; --code:#f5f5f7; --accent:#0a58ca; }
@media (prefers-color-scheme: dark) { :root { --bg:#161618; --fg:#ececf0; --muted:#9a9aa2; --line:#2c2c30; --code:#222226; --accent:#79a8ff; } }
* { box-sizing: border-box; }
body { margin:0; background:var(--bg); color:var(--fg); font:15px/1.55 -apple-system, "Segoe UI", system-ui, sans-serif; }
.wrap { display:flex; min-height:100vh; }
nav { width:250px; flex:none; border-right:1px solid var(--line); padding:20px 16px; position:sticky; top:0; height:100vh; overflow:auto; }
nav a { display:block; padding:3px 6px; border-radius:6px; color:var(--fg); text-decoration:none; font-size:14px; }
nav a:hover { background:var(--code); }
nav h2 { font-size:12px; text-transform:uppercase; letter-spacing:.06em; color:var(--muted); margin:18px 0 6px; }
main { flex:1; max-width:900px; padding:28px 40px 80px; }
h1 { font-size:26px; margin:0 0 8px; }
.decl { border-top:1px solid var(--line); padding:16px 0; }
.sig { font-family:ui-monospace, "SF Mono", Menlo, monospace; font-size:13.5px; white-space:pre-wrap; word-break:break-word; }
.kind { color:var(--muted); }
.name { font-weight:600; color:var(--accent); }
code, pre { font-family:ui-monospace, "SF Mono", Menlo, monospace; font-size:13px; background:var(--code); border-radius:5px; }
code { padding:1px 4px; } pre { padding:10px 12px; overflow:auto; } pre code { padding:0; background:none; }
.ctors { margin:8px 0 0 18px; padding:0; list-style:none; }
input { width:100%; padding:7px 10px; border:1px solid var(--line); border-radius:8px; background:var(--bg); color:var(--fg); font:inherit; }
.hit { display:block; padding:4px 0; }
.muted { color:var(--muted); }
"#;

fn page(title: &str, nav: &str, body: &str) -> String {
    format!(
        "<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\
         <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\
         <title>{}</title><style>{CSS}</style></head>\n<body><div class=\"wrap\"><nav>{nav}</nav><main>{body}</main></div></body></html>\n",
        esc(title)
    )
}

pub fn main(args: &[String], render: fn(&lee_elab::Diagnostic) -> String) -> ExitCode {
    let mut open = false;
    let mut out_dir: Option<PathBuf> = None;
    let mut file: Option<String> = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--open" => open = true,
            "-o" => match it.next() {
                Some(d) => out_dir = Some(PathBuf::from(d)),
                None => {
                    eprintln!("lee doc: `-o` needs a directory");
                    return ExitCode::from(2);
                }
            },
            s if s.starts_with('-') => {
                eprintln!("lee doc: unknown option `{s}`\nusage: lee doc [--open] [-o DIR] [FILE]");
                return ExitCode::from(2);
            }
            s => file = Some(s.to_string()),
        }
    }
    let project = crate::project::find().and_then(|p| p.ok());
    let (main_file, root, title) = match (&file, &project) {
        (Some(f), _) => {
            let p = PathBuf::from(f);
            let dir = p.parent().map(|d| d.to_path_buf()).unwrap_or_default();
            let stem = p
                .file_stem()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_default();
            (f.clone(), dir, stem)
        }
        (None, Some(p)) => {
            let mf = p.main_file();
            let dir = PathBuf::from(&mf)
                .parent()
                .map(|d| d.to_path_buf())
                .unwrap_or_default();
            (mf, dir, p.name.clone())
        }
        (None, None) => {
            eprintln!("lee doc: not in a project; give a file");
            return ExitCode::from(2);
        }
    };
    let out_dir = out_dir.unwrap_or_else(|| match &project {
        Some(p) if file.is_none() => p.root.join("build/doc"),
        _ => PathBuf::from("doc-html"),
    });
    let src = match std::fs::read_to_string(&main_file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("lee doc: cannot read {main_file}: {e}");
            return ExitCode::from(2);
        }
    };
    let mut el = lee_elab::Elaborator::new();
    if let Err(d) = el.elab_file(&main_file, &src) {
        eprint!("{}", render(&d));
        return ExitCode::from(1);
    }
    let root = root.canonicalize().unwrap_or(root);
    // Module path (`Util.Math`) → items.
    let mut modules: BTreeMap<String, (PathBuf, Vec<Item>)> = BTreeMap::new();
    let env = el.env();
    let m = lee_elab::meta::Meta::new(env, vec![]);
    let show = |e: &lee_core::Expr| lee_elab::pretty::Pretty::new(&m, env).show(e);
    for (name, (f, pos)) in &el.st.decl_pos {
        let Ok(fp) = Path::new(f).canonicalize() else {
            continue;
        };
        let Ok(rel) = fp.strip_prefix(&root) else {
            continue;
        };
        let Some(d) = env.get(name) else {
            continue;
        };
        if generated(name) || matches!(d.kind_word(), "constructor" | "recursor" | "quot") {
            continue;
        }
        let module = rel
            .with_extension("")
            .to_string_lossy()
            .replace(['/', '\\'], ".");
        let ctors = match &d.kind {
            lee_core::DeclKind::Inductive { ctors, .. } => ctors
                .iter()
                .filter_map(|c| env.get(c).map(|cd| (c.to_string(), show(&cd.ty))))
                .collect(),
            _ => vec![],
        };
        let lines_src = std::fs::read_to_string(&fp).unwrap_or_default();
        let lines: Vec<&str> = lines_src.lines().collect();
        let doc = if (pos.line as usize) <= lines.len() {
            doc_before(&lines, pos.line)
        } else {
            String::new()
        };
        let n: lee_core::Name = name.as_str().into();
        let parent: Option<lee_core::Name> = name.rsplit_once('.').map(|(p, _)| p.into());
        let kind = if el.st.classes.contains(&n) {
            "class"
        } else if el.st.structs.contains_key(&n) {
            "structure"
        } else if parent
            .as_ref()
            .and_then(|p| el.st.structs.get(p))
            .is_some_and(|si| si.fields.iter().any(|f| name.ends_with(&format!(".{f}"))))
        {
            "field"
        } else if name
            .rsplit('.')
            .next()
            .is_some_and(|l| l.starts_with("inst"))
        {
            "instance"
        } else {
            d.kind_word()
        };
        modules
            .entry(module)
            .or_insert_with(|| (fp.clone(), Vec::new()))
            .1
            .push(Item {
                name: name.clone(),
                kind,
                ty: show(&d.ty),
                doc,
                line: pos.line,
                ctors,
            });
    }
    if let Err(e) = std::fs::create_dir_all(&out_dir) {
        eprintln!("lee doc: cannot create {}: {e}", out_dir.display());
        return ExitCode::from(2);
    }
    let file_of = |m: &str| format!("{m}.html");
    let mut nav = format!(
        "<a href=\"index.html\"><strong>{}</strong></a><h2>Modules</h2>",
        esc(&title)
    );
    for m in modules.keys() {
        nav.push_str(&format!("<a href=\"{}\">{}</a>", esc(&file_of(m)), esc(m)));
    }
    let mut all = Vec::new();
    let mut count = 0;
    for (m, (path, items)) in modules.iter_mut() {
        items.sort_by(|a, b| (a.line, &a.name).cmp(&(b.line, &b.name)));
        let src = std::fs::read_to_string(&*path).unwrap_or_default();
        let lines: Vec<&str> = src.lines().collect();
        let mut body = format!("<h1>{}</h1>\n{}", esc(m), markdown(&module_doc(&lines)));
        for it in items.iter() {
            count += 1;
            all.push((it.name.clone(), it.kind, m.clone()));
            body.push_str(&format!(
                "<div class=\"decl\" id=\"{0}\"><div class=\"sig\"><span class=\"kind\">{1}</span> <a class=\"name\" href=\"#{0}\">{2}</a> : {3}</div>\n{4}",
                esc(&it.name),
                it.kind,
                esc(&it.name),
                esc(&it.ty),
                markdown(&it.doc)
            ));
            if !it.ctors.is_empty() {
                body.push_str("<ul class=\"ctors sig\">");
                for (c, t) in &it.ctors {
                    body.push_str(&format!("<li>| {} : {}</li>", esc(c), esc(t)));
                }
                body.push_str("</ul>");
            }
            body.push_str("</div>\n");
        }
        let out = out_dir.join(file_of(m));
        if let Err(e) = std::fs::write(&out, page(&format!("{m} — {title}"), &nav, &body)) {
            eprintln!("lee doc: cannot write {}: {e}", out.display());
            return ExitCode::from(2);
        }
    }
    // The index: modules and a search over every name.
    all.sort();
    let mut body = format!(
        "<h1>{}</h1><p class=\"muted\">{} declarations in {} modules</p>\
         <input id=\"q\" placeholder=\"Search names…\" autofocus><div id=\"hits\">",
        esc(&title),
        count,
        modules.len()
    );
    for (n, k, m) in &all {
        body.push_str(&format!(
            "<a class=\"hit\" href=\"{}#{}\"><span class=\"muted\">{k}</span> {}</a>",
            esc(&file_of(m)),
            esc(n),
            esc(n)
        ));
    }
    body.push_str(
        "</div><script>const q=document.getElementById('q');q.addEventListener('input',()=>{\
         const t=q.value.toLowerCase();for(const a of document.querySelectorAll('.hit'))\
         a.style.display=a.textContent.toLowerCase().includes(t)?'':'none';});</script>",
    );
    let index = out_dir.join("index.html");
    if let Err(e) = std::fs::write(&index, page(&title, &nav, &body)) {
        eprintln!("lee doc: cannot write {}: {e}", index.display());
        return ExitCode::from(2);
    }
    println!(
        "documented {count} declarations in {} modules: {}",
        modules.len(),
        index.display()
    );
    if open {
        let opener = if cfg!(target_os = "macos") {
            "open"
        } else {
            "xdg-open"
        };
        let _ = std::process::Command::new(opener).arg(&index).status();
    }
    ExitCode::SUCCESS
}
