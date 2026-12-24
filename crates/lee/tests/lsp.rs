//! `lee lsp`: a session that opens a file with an error, fixes it, saves
//! and shuts down.

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

fn frame(body: &str) -> String {
    format!("Content-Length: {}\r\n\r\n{body}", body.len())
}

fn read_msg(r: &mut impl BufRead) -> String {
    let mut len = 0;
    loop {
        let mut line = String::new();
        assert!(
            r.read_line(&mut line).unwrap() > 0,
            "the server closed its output"
        );
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some(v) = line.strip_prefix("Content-Length:") {
            len = v.trim().parse().unwrap();
        }
    }
    let mut buf = vec![0; len];
    r.read_exact(&mut buf).unwrap();
    String::from_utf8(buf).unwrap()
}

#[test]
fn lsp_session() {
    let dir = std::env::temp_dir().join(format!("lee-lsp-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("a b.lee");
    let uri = format!("file://{}", file.display().to_string().replace(' ', "%20"));
    let mut p = Command::new(env!("CARGO_BIN_EXE_lee"))
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut w = p.stdin.take().unwrap();
    let mut r = BufReader::new(p.stdout.take().unwrap());

    w.write_all(frame(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#).as_bytes())
        .unwrap();
    let m = read_msg(&mut r);
    assert!(
        m.contains(r#""id":1"#) && m.contains("textDocumentSync"),
        "{m}"
    );
    w.write_all(frame(r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#).as_bytes())
        .unwrap();

    // Errors on the second and fourth lines (0-based 1 and 3); the
    // declaration between them still checks.
    let bad = "def x : Nat := 1\\ntheorem t : x = 2 unfolding x := rfl\\ntheorem u : x = 1 unfolding x := rfl\\ndef y : Nat := true\\n";
    let open = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","languageId":"lee","version":1,"text":"{bad}"}}}}}}"#
    );
    w.write_all(frame(&open).as_bytes()).unwrap();
    let m = read_msg(&mut r);
    assert!(
        m.contains("publishDiagnostics") && m.contains(r#""line":1"#),
        "{m}"
    );
    assert!(m.contains("type mismatch"), "{m}");
    assert!(
        m.contains(r#""line":3"#) && !m.contains(r#""line":2"#),
        "{m}"
    );

    // Fix it and save: no diagnostics.
    let good = "def x : Nat := 1\\ntheorem t : x = 1 unfolding x := rfl\\n";
    let change = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{uri}","version":2}},"contentChanges":[{{"text":"{good}"}}]}}}}"#
    );
    w.write_all(frame(&change).as_bytes()).unwrap();
    let save = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didSave","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
    );
    w.write_all(frame(&save).as_bytes()).unwrap();
    let m = read_msg(&mut r);
    assert!(m.contains(r#""diagnostics":[]"#), "{m}");

    // Hovering over `x` on the second line shows its type.
    let hover = format!(
        r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{uri}"}},"position":{{"line":1,"character":12}}}}}}"#
    );
    w.write_all(frame(&hover).as_bytes()).unwrap();
    let m = read_msg(&mut r);
    assert!(m.contains(r#""id":4"#) && m.contains("x : Nat"), "{m}");

    // `x` on the second line is defined on the first.
    let def = format!(
        r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{uri}"}},"position":{{"line":1,"character":12}}}}}}"#
    );
    w.write_all(frame(&def).as_bytes()).unwrap();
    let m = read_msg(&mut r);
    assert!(
        m.contains(r#""id":5"#) && m.contains("a%20b.lee") && m.contains(r#""line":0"#),
        "{m}"
    );
    // `List.reverse` is defined in the core library.
    let text2 = "def y : List Nat := List.reverse [1]\\n";
    let open2 = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}2","languageId":"lee","version":1,"text":"{text2}"}}}}}}"#
    );
    w.write_all(frame(&open2).as_bytes()).unwrap();
    let _ = read_msg(&mut r);
    let def2 = format!(
        r#"{{"jsonrpc":"2.0","id":6,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{uri}2"}},"position":{{"line":0,"character":22}}}}}}"#
    );
    w.write_all(frame(&def2).as_bytes()).unwrap();
    let m = read_msg(&mut r);
    assert!(
        m.contains(r#""id":6"#) && m.contains("lib/core/List.lee"),
        "{m}"
    );

    // In a proof, hovering on a tactic's line shows the goals before it.
    let proof =
        "theorem z (p : Prop) (h : p) : p ∧ p := by\\n  constructor\\n  exact h\\n  exact h\\n";
    let open3 = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}3","languageId":"lee","version":1,"text":"{proof}"}}}}}}"#
    );
    w.write_all(frame(&open3).as_bytes()).unwrap();
    let m = read_msg(&mut r);
    assert!(m.contains(r#""diagnostics":[]"#), "{m}");
    for (id, line, want) in [
        (7, 1, "⊢ p ∧ p"),
        (8, 2, "h : p\\n⊢ p\\n\\np : Prop\\nh : p\\n⊢ p"),
        // and the goals after it
        (12, 3, "after:\\nno goals"),
    ] {
        let hover = format!(
            r#"{{"jsonrpc":"2.0","id":{id},"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{uri}3"}},"position":{{"line":{line},"character":0}}}}}}"#
        );
        w.write_all(frame(&hover).as_bytes()).unwrap();
        let m = read_msg(&mut r);
        assert!(
            m.contains(&format!(r#""id":{id}"#)) && m.contains(want),
            "{m}"
        );
    }

    // A local of a proof, hovered on a line with no tactic of its own.
    let proof4 =
        "theorem y (p q : Prop) (hp : p) (hq : q) : p ∧ q :=\\n  by\\n  exact ⟨hp,\\n    hq⟩\\n";
    let open4 = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}4","languageId":"lee","version":1,"text":"{proof4}"}}}}}}"#
    );
    w.write_all(frame(&open4).as_bytes()).unwrap();
    let m = read_msg(&mut r);
    assert!(m.contains(r#""diagnostics":[]"#), "{m}");
    let hover = format!(
        r#"{{"jsonrpc":"2.0","id":9,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{uri}4"}},"position":{{"line":3,"character":5}}}}}}"#
    );
    w.write_all(frame(&hover).as_bytes()).unwrap();
    let m = read_msg(&mut r);
    assert!(m.contains(r#""id":9"#) && m.contains("hq : q"), "{m}");

    // Locals of a `def` body: a `fun` binder and a `let`.
    let def5 = "def w (n : Nat) : Nat :=\\n  let k := n + 1\\n  (fun (b : Bool) =>\\n    if b then k else n) true\\n";
    let open5 = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}5","languageId":"lee","version":1,"text":"{def5}"}}}}}}"#
    );
    w.write_all(frame(&open5).as_bytes()).unwrap();
    let m = read_msg(&mut r);
    assert!(m.contains(r#""diagnostics":[]"#), "{m}");
    for (id, line, ch, want) in [(10, 3, 7, "b : Bool"), (11, 3, 14, "k : Nat")] {
        let hover = format!(
            r#"{{"jsonrpc":"2.0","id":{id},"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{uri}5"}},"position":{{"line":{line},"character":{ch}}}}}}}"#
        );
        w.write_all(frame(&hover).as_bytes()).unwrap();
        let m = read_msg(&mut r);
        assert!(
            m.contains(&format!(r#""id":{id}"#)) && m.contains(want),
            "{m}"
        );
    }

    // An unknown request gets an error.
    w.write_all(
        frame(r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/rename","params":{}}"#).as_bytes(),
    )
    .unwrap();
    let m = read_msg(&mut r);
    assert!(m.contains(r#""id":2"#) && m.contains("-32601"), "{m}");

    // Completion: `List.rev` (column 20 to 28 of the second document)
    // offers `List.reverse`, replacing the whole dotted prefix.
    let comp = format!(
        r#"{{"jsonrpc":"2.0","id":20,"method":"textDocument/completion","params":{{"textDocument":{{"uri":"{uri}2"}},"position":{{"line":0,"character":28}}}}}}"#
    );
    w.write_all(frame(&comp).as_bytes()).unwrap();
    let m = read_msg(&mut r);
    assert!(
        m.contains(r#""id":20"#)
            && m.contains(r#""label":"List.reverse""#)
            && m.contains(r#""character":20"#),
        "{m}"
    );

    w.write_all(frame(r#"{"jsonrpc":"2.0","id":3,"method":"shutdown"}"#).as_bytes())
        .unwrap();
    let m = read_msg(&mut r);
    assert!(
        m.contains(r#""id":3"#) && m.contains(r#""result":null"#),
        "{m}"
    );
    w.write_all(frame(r#"{"jsonrpc":"2.0","method":"exit"}"#).as_bytes())
        .unwrap();
    drop(w);
    assert!(p.wait().unwrap().success());
    let _ = std::fs::remove_dir_all(&dir);
}
