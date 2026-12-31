//! The elaborator: surface syntax to kernel terms.
//!
//! It is untrusted. Every declaration it makes is checked by the kernel
//! before it enters the environment. The design rules:
//!
//! - Deterministic: unification solves only patterns (forced solutions);
//!   instance search tries instances in a fixed order; recursion is tried on
//!   arguments from left to right.
//! - Pattern matching compiles to `T.casesOn` (an abbrev over `T.rec`).
//! - Structural recursion compiles to `T.brecOn` (course-of-values).
//! - `partial def` is opaque to the kernel: its value is `default`.

pub mod auxgen;
pub mod cache;
mod cache_bin;
pub mod decls;
pub mod derive;
pub mod elab;
pub mod matcher;
pub mod meta;
pub mod pretty;
pub mod sat;
pub mod sugar;
pub mod tactic;

use lee_core::env::Environment;
use lee_core::level::Name;
use lee_core::syntax::Command;
use lee_syntax::ast;
use lee_syntax::lexer::Pos;
use std::collections::{HashMap, HashSet};
use std::fmt;

pub const PRELUDE: &str = include_str!("prelude.lee");

/// `lib/core`, loaded after the prelude in every file, in this order.
pub const CORE: &[(&str, &str)] = &[
    ("lib/core/Basic.lee", include_str!("../core/Basic.lee")),
    ("lib/core/Nat.lee", include_str!("../core/Nat.lee")),
    ("lib/core/List.lee", include_str!("../core/List.lee")),
    ("lib/core/Char.lee", include_str!("../core/Char.lee")),
    ("lib/core/String.lee", include_str!("../core/String.lee")),
    ("lib/core/Array.lee", include_str!("../core/Array.lee")),
    ("lib/core/UInt.lee", include_str!("../core/UInt.lee")),
    ("lib/core/Float.lee", include_str!("../core/Float.lee")),
    ("lib/core/IO.lee", include_str!("../core/IO.lee")),
];

#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub file: String,
    pub pos: Pos,
    pub msg: String,
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(
            f,
            "{}:{}:{}: error: {}",
            self.file, self.pos.line, self.pos.col, self.msg
        )
    }
}

impl Diagnostic {
    pub fn to_json(&self) -> String {
        format!(
            "{{\"file\":{},\"line\":{},\"col\":{},\"severity\":\"error\",\"message\":{}}}",
            json_str(&self.file),
            self.pos.line,
            self.pos.col,
            json_str(&self.msg)
        )
    }
}

pub fn json_str(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

#[derive(Clone, Debug)]
pub struct StructInfo {
    pub ctor: Name,
    pub fields: Vec<Name>,
    pub nparams: usize,
    pub defaults: HashMap<String, ast::Expr>,
    /// `extends`: the field holding each parent (`toP`) and the parent.
    pub parents: Vec<(Name, Name)>,
}

impl State {
    /// The fields of a structure as written in an instance: its own, then
    /// those of its parents (recursively), without the `toP` fields.
    pub fn flat_fields(&self, s: &Name) -> Vec<Name> {
        let Some(info) = self.structs.get(s) else {
            return vec![];
        };
        let mut out: Vec<Name> = Vec::new();
        for (pf, p) in &info.parents {
            for f in self.flat_fields(p) {
                if !out.contains(&f) {
                    out.push(f);
                }
            }
            let _ = pf;
        }
        for f in &info.fields {
            if !info.parents.iter().any(|(pf, _)| pf == f) && !out.contains(f) {
                out.push(f.clone());
            }
        }
        out
    }
}

/// An elaborated `#eval e`: closed, with universe levels set to zero.
#[derive(Clone, Debug)]
pub struct EvalCmd {
    pub value: lee_core::expr::Expr,
    pub ty: lee_core::expr::Expr,
    pub pos: Pos,
    /// `value` is the `repr` of the value: print the string as it is.
    pub raw: bool,
}

/// What a declaration left for the back end: the definition with its
/// recursive calls and matches as written (case trees over `casesOn`).
#[derive(Clone, Debug)]
pub struct RuntimeDef {
    pub lparams: Vec<Name>,
    pub value: lee_core::Expr,
    /// `partial def` or recursive: the kernel value is not the runtime one.
    pub recursive: bool,
}

/// The elaborator's state across declarations.
/// An instance-search cache key: fingerprint, abstracted goal (with the
/// types of its locals), the declaration's `unfolding`.
pub type SynthKey = (u64, lee_core::Expr, Vec<Name>);

pub struct State {
    pub env: Environment,
    /// The current namespace, `""` at the root.
    pub ns: String,
    /// Open `namespace` and `section` blocks: (is_namespace, name, opens len, universes len).
    pub blocks: Vec<(bool, String, usize, usize)>,
    /// `variable` binders in scope, and how many each open block started with.
    pub variables: Vec<lee_syntax::ast::Binder>,
    pub var_marks: Vec<usize>,
    pub opens: Vec<String>,
    pub universes: Vec<String>,
    pub instances: HashMap<Name, Vec<Name>>,
    /// Instances found for closed goals at the top of a search, keyed by
    /// a fingerprint of everything the search reads (see `Elab::synth`).
    pub synth_cache: std::cell::RefCell<HashMap<SynthKey, lee_core::Expr>>,
    /// `instance (priority := n)`; absent means 1000.
    pub inst_prio: HashMap<Name, u32>,
    /// Accessors a structure inherits from a parent (`D.inv`, an `abbrev`
    /// of `C.inv (D.toC self)`): `rw` sees through them (leemath #38).
    pub inherited_acc: std::collections::HashSet<Name>,
    /// Declarations that failed (with `--all-errors`): a later use says so
    /// rather than reading `Q.g` as a field of `Q` (leemath #52).
    pub failed_decls: std::collections::HashSet<String>,
    /// `scoped instance`s and their namespaces: used only while it is open.
    pub inst_scoped: HashMap<Name, String>,
    /// How many leading binders of the declaration being elaborated came
    /// from `variable`.
    pub var_prefix: usize,
    /// The `variable` parameters a `def` by arms begins with: in its
    /// equations (as in Lean), a call may leave them out.
    pub def_vars: HashMap<Name, Vec<String>>,
    /// Theorems marked `@[simp]`, used by the `simp` tactic.
    pub simp_lemmas: Vec<String>,
    /// Definitions a tactic unfolded in the current declaration.
    pub tac_unfold: std::cell::RefCell<Vec<Name>>,
    /// `where` helpers that call their definition back, by the names a
    /// call may use: inside the definition, `g a b` is `match a, b with`
    /// and `g`'s arms (leeda #3).
    pub inline_arms: std::cell::RefCell<HashMap<String, Vec<lee_syntax::ast::Arm>>>,
    /// Namespaces of definitions whose equations `simp`/`rw` are using:
    /// their right-hand sides were written there, so names that do not
    /// resolve here are looked up there too.
    pub eq_ns: std::cell::RefCell<Vec<String>>,
    /// Axioms a tactic needs declared before the current declaration
    /// (`smt`: what the external solver vouches for).
    pub tac_axioms: std::cell::RefCell<Vec<lee_core::syntax::Command>>,
    /// The full name of the declaration being elaborated.
    pub cur_decl: std::cell::RefCell<String>,
    /// The parameters of each class marked `outParam`.
    pub out_params: HashMap<Name, Vec<usize>>,
    /// The binders and arms of each `def` given by arms: `simp [f]` turns
    /// them into its equations (`f pats = rhs`, each proved by `rfl`).
    pub def_arms: HashMap<Name, (Vec<lee_syntax::ast::Binder>, Vec<lee_syntax::ast::Arm>)>,
    pub classes: HashSet<Name>,
    pub structs: HashMap<Name, StructInfo>,
    /// Groups of the environment before user code (the kernel prelude).
    pub kernel_groups: usize,
    /// Groups after the Lee prelude.
    pub prelude_groups: usize,
    pub runtime: HashMap<Name, RuntimeDef>,
    /// `#check` and similar output.
    pub messages: Vec<String>,
    /// `@[extern "prim"]`: the VM runs the primitive instead of the value.
    pub externs: HashMap<Name, String>,
    /// Definitions marked `@[unsafe]`: only `@[unsafe]` definitions, theorems
    /// and `@[trusted]` definitions may use them.
    pub unsafe_decls: HashSet<Name>,
    /// The `Ptr` effect: `@[extern_c]` functions that take or return a
    /// `Ptr`, and the definitions that use one (not through a `@[trusted]`
    /// definition). A `@[safe]` definition may use none of these.
    pub ptr_decls: HashSet<Name>,
    /// `@[trusted]` definitions: they use unsafe ones and vouch for it.
    pub trusted_decls: Vec<Name>,
    /// The preconditions of a function with `requires`: the names of the
    /// arguments the elaborator proves at each call.
    pub auto_params: HashMap<Name, Vec<String>>,
    /// `@[macro_inline]`: the back end inlines these, so arguments the body
    /// does not use in a branch are not evaluated.
    pub macro_inline: HashSet<Name>,
    /// Files already imported (canonical paths), and the chain being
    /// imported now, to report cycles.
    pub imported: Vec<String>,
    /// Set by a recursive call whose argument before the recursion
    /// argument changes: structural recursion retries with it varying.
    pub vary_hint: std::cell::Cell<Option<usize>>,
    /// Set when a definition's body refers to the definition itself.
    pub rec_used: std::cell::Cell<bool>,
    /// `export` aliases: short name → full name. Also `Lean.n` → `n` for
    /// a Lean declaration that is the same as Lee's.
    pub aliases: HashMap<String, String>,
    /// `protected` declarations: a bare last component (`mul_two_pow`)
    /// never names them through the namespace or `open`; `Hdl.mul_two_pow`
    /// does, as in Lean.
    pub protected: std::collections::HashSet<String>,
    /// Lean declarations (`import Lean.…`), loaded on first use.
    pub lean: Option<Box<lee_lean::to_core::Importer>>,
    /// The source of the file being elaborated.
    pub src: String,
    /// `@[export_c "sym"]`: the C symbol, the Lee function taking and
    /// returning `Nat`s that it runs, and its arity.
    /// `@[export_c]`: the C symbol, the wrapper, its arity, and the codes
    /// of its arguments and result (`n` a number, `s` a string).
    pub exports: Vec<(String, String, usize, String)>,
    pub importing: Vec<String>,
    /// Two-pass elaboration of `partial def` groups: 1 adds the kernel
    /// declarations only, 2 elaborates the runtime bodies only.
    pub phase: u8,
    /// `#eval e`, in order, for `lee run`.
    pub evals: Vec<EvalCmd>,
    pub file: String,
    /// Where each kernel declaration comes from: the file and the position
    /// of the source declaration that made it.
    pub decl_pos: HashMap<String, (String, Pos)>,
    /// When set (by the language server): the goals before each tactic of
    /// the file being checked (not of its imports), with the tactic's
    /// position.
    pub goal_log: std::cell::RefCell<Option<Vec<(Pos, String)>>>,
    /// `trace_state` output, moved to `messages` after each declaration.
    pub trace_out: std::cell::RefCell<Vec<String>>,
    /// While goals are recorded: each local a term binds, as (line, name,
    /// type), for hovering in `def` bodies.
    pub local_log: std::cell::RefCell<Vec<(u32, String, String)>>,
    /// While goals are recorded: the goals after each tactic that succeeded.
    pub after_log: std::cell::RefCell<Vec<(Pos, String)>>,
    /// The source text of the top-level declaration being elaborated: the
    /// proof cache's key (with the name).
    pub decl_text: String,
    /// Set while a cached proof the kernel refused is elaborated afresh.
    pub cache_off: std::cell::Cell<bool>,
    /// The digest of `src` (kept with it): part of a definition's cache key.
    pub src_digest: String,
    /// A running digest of every file imported so far, in order: with
    /// `src_digest` it fixes everything a declaration's elaboration sees.
    pub loaded_digest: String,
}

impl State {
    /// `n` found only through `open`, in two or more opened namespaces
    /// (`open A B`, both with `foo`): those, so that the use is an error
    /// as in Lean rather than the last one opened winning.
    /// `n` names a declaration that failed to check earlier in the file.
    pub fn failed_decl(&self, n: &str) -> Option<String> {
        if self.failed_decls.is_empty() {
            return None;
        }
        let mut ns = self.ns.clone();
        loop {
            let c = if ns.is_empty() {
                n.to_string()
            } else {
                format!("{ns}.{n}")
            };
            if self.failed_decls.contains(&c) {
                return Some(c);
            }
            if ns.is_empty() {
                return None;
            }
            match ns.rfind('.') {
                Some(i) => ns.truncate(i),
                None => ns.clear(),
            }
        }
    }

    pub fn ambiguous_open(&self, n: &str) -> Vec<String> {
        if n.starts_with("_root_.") || self.env.get(n).is_some() {
            return vec![];
        }
        let bare = !n.contains('.');
        let hidden = |c: &str| bare && self.protected.contains(c);
        let mut ns = self.ns.clone();
        while !ns.is_empty() {
            let c = format!("{ns}.{n}");
            if self.env.get(&c).is_some() && !hidden(&c) {
                return vec![];
            }
            match ns.rfind('.') {
                Some(i) => ns.truncate(i),
                None => ns.clear(),
            }
        }
        let mut found: Vec<String> = Vec::new();
        for o in &self.opens {
            let c = format!("{o}.{n}");
            if hidden(&c) {
                continue;
            }
            if let Some(d) = self.env.get(&c) {
                // An inherited accessor is its parent's (`D.inv` is `C.inv`).
                if self.inherited_acc.contains(&d.name) {
                    continue;
                }
                let full = d.name.to_string();
                if !found.contains(&full) {
                    found.push(full);
                }
            }
        }
        if found.len() < 2 {
            return vec![];
        }
        found
    }

    pub fn resolve_global(&self, n: &str) -> Option<Name> {
        // `_root_.n` names `n` itself, whatever the namespace.
        if let Some(r) = n.strip_prefix("_root_.") {
            return self.env.get(r).map(|d| d.name.clone());
        }
        let mut cands = Vec::new();
        let mut ns = self.ns.clone();
        loop {
            if ns.is_empty() {
                break;
            }
            cands.push(format!("{ns}.{n}"));
            match ns.rfind('.') {
                Some(i) => ns.truncate(i),
                None => ns.clear(),
            }
        }
        cands.push(n.to_string());
        for o in self.opens.iter().rev() {
            cands.push(format!("{o}.{n}"));
        }
        let bare = !n.contains('.');
        for c in cands {
            if bare && c != n && self.protected.contains(&c) {
                continue;
            }
            if let Some(d) = self.env.get(&c) {
                return Some(d.name.clone());
            }
        }
        if let Some(d) = self.aliases.get(n).and_then(|f| self.env.get(f)) {
            return Some(d.name.clone());
        }
        for ens in self.eq_ns.borrow().iter().rev() {
            let mut ns = ens.clone();
            while !ns.is_empty() {
                if let Some(d) = self.env.get(&format!("{ns}.{n}")) {
                    return Some(d.name.clone());
                }
                match ns.rfind('.') {
                    Some(i) => ns.truncate(i),
                    None => ns.clear(),
                }
            }
        }
        // `A.b` where `A` is an alias of `X.A`: `X.A.b` (`open X (Form)`
        // then `Form.imp`).
        let mut i = n.len();
        while let Some(j) = n[..i].rfind('.') {
            if let Some(f) = self.aliases.get(&n[..j]) {
                if let Some(d) = self.env.get(&format!("{f}{}", &n[j..])) {
                    return Some(d.name.clone());
                }
            }
            i = j;
        }
        None
    }

    /// The namespace `n` names from here: `ns.n` or `n`, if any constant
    /// lives in it.
    pub fn resolve_namespace(&self, n: &str) -> Option<String> {
        let mut cands = Vec::new();
        if !self.ns.is_empty() {
            cands.push(format!("{}.{n}", self.ns));
        }
        cands.push(n.to_string());
        cands.into_iter().find(|c| {
            let pre = format!("{c}.");
            self.env.get(c).is_some() || self.env.order().iter().any(|k| k.starts_with(&pre))
        })
    }

    pub fn full_name(&self, short: &str) -> String {
        if self.ns.is_empty() {
            short.to_string()
        } else {
            format!("{}.{}", self.ns, short)
        }
    }
}

pub struct Elaborator {
    pub st: State,
}

impl Default for Elaborator {
    fn default() -> Self {
        Self::new()
    }
}

impl Elaborator {
    /// The kernel prelude plus the Lee prelude.
    pub fn new() -> Self {
        let env = lee_core::prelude::environment();
        let kernel_groups = env.groups().len();
        let mut st = State {
            env,
            ns: String::new(),
            blocks: vec![],
            variables: vec![],
            var_marks: vec![],
            opens: vec![],
            universes: vec![],
            instances: HashMap::new(),
            synth_cache: Default::default(),
            inst_scoped: HashMap::new(),
            var_prefix: 0,
            def_vars: HashMap::new(),
            inst_prio: HashMap::new(),
            inherited_acc: std::collections::HashSet::new(),
            failed_decls: std::collections::HashSet::new(),
            simp_lemmas: Vec::new(),
            tac_unfold: std::cell::RefCell::new(Vec::new()),
            inline_arms: std::cell::RefCell::new(HashMap::new()),
            eq_ns: std::cell::RefCell::new(Vec::new()),
            tac_axioms: std::cell::RefCell::new(Vec::new()),
            cur_decl: std::cell::RefCell::new(String::new()),
            out_params: HashMap::new(),
            def_arms: HashMap::new(),
            classes: HashSet::new(),
            structs: HashMap::new(),
            kernel_groups,
            prelude_groups: kernel_groups,
            runtime: HashMap::new(),
            externs: HashMap::new(),
            unsafe_decls: HashSet::new(),
            ptr_decls: HashSet::new(),
            trusted_decls: Vec::new(),
            auto_params: HashMap::new(),
            evals: Vec::new(),
            macro_inline: HashSet::new(),
            phase: 0,
            imported: Vec::new(),
            protected: Default::default(),
            aliases: HashMap::new(),
            lean: None,
            src: String::new(),
            exports: Vec::new(),
            decl_pos: HashMap::new(),
            goal_log: std::cell::RefCell::new(None),
            trace_out: std::cell::RefCell::new(Vec::new()),
            local_log: std::cell::RefCell::new(Vec::new()),
            after_log: std::cell::RefCell::new(Vec::new()),
            decl_text: String::new(),
            src_digest: String::new(),
            loaded_digest: String::new(),
            cache_off: std::cell::Cell::new(false),
            vary_hint: std::cell::Cell::new(None),
            rec_used: std::cell::Cell::new(false),
            importing: Vec::new(),
            messages: vec![],
            file: "<prelude>".into(),
        };
        // LEE_TIME: the time each part of the prelude takes, on stderr.
        let timing = std::env::var_os("LEE_TIME").is_some();
        let t0 = std::time::Instant::now();
        if let Err(e) = decls::elab_source(&mut st, PRELUDE) {
            panic!("the Lee prelude failed to elaborate: {e}");
        }
        if timing {
            eprintln!("lee: prelude {:?}", t0.elapsed());
        }
        for (file, src) in CORE {
            let t = std::time::Instant::now();
            st.file = file.to_string();
            if let Err(e) = decls::elab_source(&mut st, src) {
                panic!("the core library failed to elaborate: {e}");
            }
            st.ns.clear();
            st.opens.clear();
            if timing {
                eprintln!("lee: {file} {:?}", t.elapsed());
            }
        }
        st.file.clear();
        st.prelude_groups = st.env.groups().len();
        st.ns.clear();
        st.opens.clear();
        st.universes.clear();
        Elaborator { st }
    }

    /// What a name in the elaborated file stands for: its full name and
    /// type, as `name : type`. Dotted words are tried with fewer leading
    /// components too (`h.symm`, `xs.map`).
    pub fn describe(&self, word: &str) -> Option<String> {
        let mut w = word.trim_matches('.');
        loop {
            if let Some(n) = self.st.resolve_global(w) {
                let d = self.st.env.get(n.as_ref())?;
                let m = meta::Meta::new(&self.st.env, vec![]);
                let ty = pretty::Pretty::new(&m, &self.st.env).show(&d.ty);
                return Some(format!("{n} : {ty}"));
            }
            w = &w[w.find('.')? + 1..];
        }
    }

    /// Completions for `prefix` (a name being typed, maybe dotted): names
    /// in the environment that start with it, in full or by their last
    /// component, as (text to insert, kind word, type). At most `max`.
    pub fn complete(&self, prefix: &str, max: usize) -> Vec<(String, &'static str, String)> {
        let generated = |n: &str| {
            let last = n.rsplit('.').next().unwrap_or(n);
            last.starts_with('_')
                || last.starts_with("match_")
                || n.contains("._")
                || n.contains('✝')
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
                ]
                .contains(&last)
        };
        // `xs.ma` where `xs` is not a namespace: complete `ma` alone.
        let (ns, rest) = match prefix.rsplit_once('.') {
            Some((a, b)) => (Some(a), b),
            None => (None, prefix),
        };
        let ns_full = ns.and_then(|a| self.st.resolve_namespace(a).or(Some(a.to_string())));
        let mut hits: Vec<(u8, String, String)> = Vec::new();
        for n in self.st.env.order() {
            let n: &str = n;
            if generated(n) {
                continue;
            }
            let (rank, insert) = match &ns_full {
                Some(nsf) => match n
                    .strip_prefix(nsf.as_str())
                    .and_then(|r| r.strip_prefix('.'))
                {
                    Some(r) if r.starts_with(rest) && !r.contains('.') => {
                        (0, format!("{}.{r}", ns.unwrap_or("")))
                    }
                    _ => continue,
                },
                None => {
                    let last = n.rsplit('.').next().unwrap_or(n);
                    if n.starts_with(rest) {
                        (if n.contains('.') { 1 } else { 0 }, n.to_string())
                    } else if last.starts_with(rest) {
                        (2, n.to_string())
                    } else {
                        continue;
                    }
                }
            };
            hits.push((rank, insert, n.to_string()));
        }
        hits.sort_by(|a, b| (a.0, a.1.len(), &a.1).cmp(&(b.0, b.1.len(), &b.1)));
        hits.dedup_by(|a, b| a.1 == b.1);
        let m = meta::Meta::new(&self.st.env, vec![]);
        hits.into_iter()
            .take(max)
            .filter_map(|(_, insert, n)| {
                let d = self.st.env.get(&n)?;
                let ty = pretty::Pretty::new(&m, &self.st.env).show(&d.ty);
                Some((insert, d.kind_word(), ty))
            })
            .collect()
    }

    /// Record the goals before each tactic (see `goals_at`).
    pub fn record_goals(&mut self) {
        *self.st.goal_log.borrow_mut() = Some(Vec::new());
    }

    /// The goals before the first tactic on `line` (from 1), if any tactic
    /// starts there.
    pub fn goals_at(&self, line: u32) -> Option<String> {
        self.st
            .goal_log
            .borrow()
            .as_ref()?
            .iter()
            .filter(|(p, _)| p.line == line)
            .min_by_key(|(p, _)| p.col)
            .map(|(_, g)| g.clone())
    }

    /// The goals after the last tactic that starts on `line` (from 1).
    pub fn goals_after(&self, line: u32) -> Option<String> {
        self.st
            .after_log
            .borrow()
            .iter()
            .filter(|(p, _)| p.line == line)
            .max_by_key(|(p, _)| p.col)
            .map(|(_, g)| g.clone())
    }

    /// The type of the local `name` in the proof at `line` (from 1), as
    /// `name : T`: read from the goals of the last tactic at or before
    /// that line (so after an `intro`, the next tactic's goals have it).
    pub fn local_at(&self, line: u32, name: &str) -> Option<String> {
        let log = self.st.goal_log.borrow();
        let log = log.as_ref()?;
        let find = |g: &str| {
            let first = g.split("\n\n").next().unwrap_or("");
            first
                .lines()
                .find(|l| l.strip_prefix(name).is_some_and(|r| r.starts_with(" : ")))
                .map(|l| l.to_string())
        };
        // The tactics on this line and up to the next one after it, then
        // backwards (a hypothesis introduced on this line shows in the
        // next tactic's goals).
        let mut after: Vec<&(Pos, String)> = log.iter().filter(|(p, _)| p.line > line).collect();
        after.sort_by_key(|(p, _)| (p.line, p.col));
        let mut before: Vec<&(Pos, String)> = log.iter().filter(|(p, _)| p.line <= line).collect();
        before.sort_by_key(|(p, _)| std::cmp::Reverse((p.line, p.col)));
        before
            .iter()
            .take(1)
            .chain(after.iter().take(1))
            .chain(before.iter().skip(1).take(20))
            .find_map(|(_, g)| find(g))
            .or_else(|| {
                // A local bound by a term (`fun`, `let`, a binder): the
                // nearest one with that name at or before the line.
                self.st
                    .local_log
                    .borrow()
                    .iter()
                    .filter(|(l, n, _)| *l <= line && n == name)
                    .max_by_key(|(l, _, _)| *l)
                    .map(|(_, n, t)| format!("{n} : {t}"))
            })
    }

    /// Where a name in the elaborated file is declared: file and position.
    pub fn locate(&self, word: &str) -> Option<(String, Pos)> {
        let mut w = word.trim_matches('.');
        loop {
            if let Some(n) = self.st.resolve_global(w) {
                return self.st.decl_pos.get(&n.to_string()).cloned();
            }
            w = &w[w.find('.')? + 1..];
        }
    }

    /// Elaborates a whole file, going on after errors: all of them.
    pub fn elab_file_all(&mut self, file: &str, src: &str) -> Vec<Diagnostic> {
        self.st.file = file.to_string();
        decls::elab_source_all(&mut self.st, src)
    }

    /// Elaborates a whole file. Stops at the first error.
    pub fn elab_file(&mut self, file: &str, src: &str) -> Result<(), Diagnostic> {
        self.st.file = file.to_string();
        decls::elab_source(&mut self.st, src)
    }

    /// The user's declarations as `.core` text (the Lee prelude included,
    /// so that `lee-check` can check the output by itself).
    pub fn core_text(&self, with_prelude: bool) -> String {
        let from = if with_prelude {
            self.st.kernel_groups
        } else {
            self.st.prelude_groups
        };
        let mut out = String::new();
        for g in &self.st.env.groups()[from..] {
            out.push_str(&lee_core::print::group_to_string(&self.st.env, g));
            out.push('\n');
        }
        out
    }

    /// What the checked file takes on trust, beyond the kernel: axioms
    /// (including those an `smt` call added), `@[trusted]` and `@[unsafe]`
    /// definitions, and primitives the VM or C runs instead of a definition's
    /// body (`@[extern]`, `@[extern_c]`), each with its declaration's name;
    /// only declarations after the Lee prelude.
    pub fn trust_report(&self) -> Vec<(&'static str, Vec<String>)> {
        let mut user: Vec<&Name> = Vec::new();
        for g in &self.st.env.groups()[self.st.prelude_groups..] {
            user.extend(g.iter());
        }
        let has = |n: &Name| user.contains(&n);
        let mut axioms = Vec::new();
        for n in &user {
            if let Some(d) = self.st.env.get(n) {
                if matches!(d.kind, lee_core::env::DeclKind::Axiom) {
                    axioms.push(n.to_string());
                }
            }
        }
        let mut trusted: Vec<String> = self
            .st
            .trusted_decls
            .iter()
            .map(|n| n.to_string())
            .collect();
        let mut unsafe_: Vec<String> = self
            .st
            .unsafe_decls
            .iter()
            .filter(|n| has(n))
            .map(|n| n.to_string())
            .collect();
        let mut ptr: Vec<String> = self
            .st
            .ptr_decls
            .iter()
            .filter(|n| has(n))
            .map(|n| n.to_string())
            .collect();
        let mut prims: Vec<String> = Vec::new();
        let mut cfuns: Vec<String> = Vec::new();
        for (n, p) in &self.st.externs {
            if !has(n) {
                continue;
            }
            match p.strip_prefix("ffi:") {
                Some(rest) => {
                    let sym = rest.split(':').nth(1).unwrap_or(rest);
                    let f = n.to_string();
                    let f = f.strip_suffix(".ffiRaw").unwrap_or(&f);
                    cfuns.push(format!("{f} ({sym})"));
                }
                None => prims.push(format!("{n} ({p})")),
            }
        }
        for v in [
            &mut axioms,
            &mut trusted,
            &mut unsafe_,
            &mut ptr,
            &mut prims,
            &mut cfuns,
        ] {
            v.sort();
        }
        vec![
            ("axioms", axioms),
            ("trusted", trusted),
            ("unsafe", unsafe_),
            ("Ptr", ptr),
            ("primitives", prims),
            ("C functions", cfuns),
        ]
    }

    pub fn user_commands(&self) -> usize {
        self.st.env.groups().len() - self.st.prelude_groups
    }

    pub fn env(&self) -> &Environment {
        &self.st.env
    }
}

#[allow(dead_code)]
fn _cmd(_: Command) {}

#[cfg(test)]
mod tests;
