//! The bytecode interpreter.

use crate::bytecode::{Code, Op, Prim};
use crate::value::{Closure, Pap, Value};
use lee_core::bignum::BigNat;
use std::io::{BufRead, Write};
use std::rc::Rc;

pub enum Global {
    Ready(Value),
    /// A constant still to evaluate, with its code (arity 0).
    Caf(u32),
    Running,
}

struct Frame {
    code: u32,
    pc: u32,
    base: usize,
    env: Option<Rc<Closure>>,
    /// Arguments to apply the result to (over-saturated calls).
    after: Vec<Value>,
}

pub struct Machine {
    pub codes: Vec<Code>,
    pub consts: Vec<Value>,
    pub globals: Vec<Global>,
    pub global_names: Vec<String>,
    stack: Vec<Value>,
    frames: Vec<Frame>,
    pub out: Box<dyn Write>,
    pub args: Vec<String>,
    /// The last file system primitive's error: code (0: none) and text.
    io_err: (u64, String),
    /// The last child process's exit code and standard error.
    proc: (u64, String),
    /// Open sockets by handle, the next handle, and the last peer address.
    socks: std::collections::HashMap<u64, Sock>,
    /// Connections `IO.netPoll` accepted on a listener, for its next `netAccept`.
    pending: std::collections::HashMap<u64, (std::net::TcpStream, std::net::SocketAddr)>,
    next_sock: u64,
    peer: String,
    /// Children started by `IO.procSpawn`, by handle (1, 2, …).
    children: std::collections::HashMap<u64, Spawned>,
    next_child: u64,
}

/// A child process the program talks to: its standard input and output.
struct Spawned {
    child: std::process::Child,
    stdin: Option<std::process::ChildStdin>,
    stdout: std::io::BufReader<std::process::ChildStdout>,
}

/// A socket the program opened.
enum Sock {
    Listener(std::net::TcpListener),
    Stream(std::net::TcpStream),
    Udp(std::net::UdpSocket),
    /// A listener whose connections speak TLS.
    TlsListener(std::net::TcpListener, std::sync::Arc<rustls::ServerConfig>),
    Tls(crate::tls::Stream),
}

/// A float's bits, with every NaN the same (runtime/lee.c does the same),
/// so that the VM and native programs agree.
fn float_bits(x: f64) -> u64 {
    if x.is_nan() {
        0x7ff8_0000_0000_0000
    } else {
        x.to_bits()
    }
}

/// `Float.un`'s operations (lib/core/Float.lee, runtime/lee.c).
fn float_un(op: u64, a: f64) -> f64 {
    match op {
        0 => -a,
        1 => a.abs(),
        2 => a.sqrt(),
        3 => a.exp(),
        4 => a.ln(),
        5 => a.sin(),
        6 => a.cos(),
        7 => a.tan(),
        8 => a.asin(),
        9 => a.acos(),
        10 => a.atan(),
        11 => a.floor(),
        12 => a.ceil(),
        13 => a.round(),
        14 => a.trunc(),
        15 => a.sinh(),
        16 => a.cosh(),
        17 => a.tanh(),
        18 => a.log2(),
        19 => a.log10(),
        20 => a.exp2(),
        21 => a.cbrt(),
        _ => f64::NAN,
    }
}

/// `Float.bin`'s operations: arithmetic gives bits, comparisons 0 or 1.
fn float_bin(op: u64, a: f64, b: f64) -> u64 {
    let f = match op {
        0 => a + b,
        1 => a - b,
        2 => a * b,
        3 => a / b,
        4 => a.powf(b),
        5 => a.atan2(b),
        6 => return (a < b) as u64,
        7 => return (a <= b) as u64,
        8 => return (a == b) as u64,
        9 => {
            // C's fmin and fmax: a NaN argument loses.
            if a.is_nan() {
                b
            } else if b.is_nan() || a <= b {
                a
            } else {
                b
            }
        }
        10 => {
            if a.is_nan() {
                b
            } else if b.is_nan() || a >= b {
                a
            } else {
                b
            }
        }
        11 => a % b,
        _ => f64::NAN,
    };
    float_bits(f)
}

/// The shortest `d.ddde±x` that reads back as `a` (`inf`, `-inf`, `NaN`).
fn float_sci(a: f64) -> String {
    if a.is_nan() {
        return "NaN".into();
    }
    if a.is_infinite() {
        return if a > 0.0 { "inf".into() } else { "-inf".into() };
    }
    for p in 0..17 {
        let s = format!("{a:.p$e}");
        if s.parse::<f64>() == Ok(a) {
            return s;
        }
    }
    format!("{a:.16e}")
}

/// When the program started, for `IO.monoNanos`.
static MONO_START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();

/// An `std::io::Error`'s text without its `(os error N)`.
fn strip_os(text: &str) -> String {
    match text.find(" (os error") {
        Some(i) => text[..i].to_string(),
        None => text.to_string(),
    }
}

/// Runs a command to the end: its exit code (128 + n for signal n), standard
/// output and standard error. Standard input is written from another
/// thread, so that a child filling its output pipe cannot block it.
#[allow(clippy::too_many_arguments)]
fn run_process(
    cmd: &str,
    args: &[String],
    input: String,
    cwd: &str,
    env: &[String],
    timeout_ms: u64,
    inherit: bool,
) -> std::io::Result<(u64, String, String)> {
    use std::io::{Read as _, Write as _};
    use std::process::{Command, Stdio};
    let mut c = Command::new(cmd);
    c.args(args).stdin(Stdio::piped());
    if inherit {
        c.stdout(Stdio::inherit()).stderr(Stdio::inherit());
    } else {
        c.stdout(Stdio::piped()).stderr(Stdio::piped());
    }
    if !cwd.is_empty() {
        c.current_dir(cwd);
    }
    if timeout_ms > 0 {
        // Its own process group, so that the kill reaches what it starts.
        use std::os::unix::process::CommandExt as _;
        c.process_group(0);
    }
    for kv in env {
        match kv.split_once('=') {
            Some((k, v)) => c.env(k, v),
            None => c.env_remove(kv),
        };
    }
    let mut child = c.spawn()?;
    let mut stdin = child.stdin.take();
    let writer = std::thread::spawn(move || {
        if let Some(s) = stdin.as_mut() {
            let _ = s.write_all(input.as_bytes());
        }
    });
    // Read both outputs on threads, so that the child never blocks on a
    // full pipe while this thread waits (with the timeout) for it to end.
    let reader = |p: Option<Box<dyn std::io::Read + Send>>| {
        std::thread::spawn(move || {
            let mut b = Vec::new();
            if let Some(mut p) = p {
                let _ = p.read_to_end(&mut b);
            }
            b
        })
    };
    let out_t = reader(child.stdout.take().map(|p| Box::new(p) as _));
    let err_t = reader(child.stderr.take().map(|p| Box::new(p) as _));
    let start = std::time::Instant::now();
    let status = loop {
        if let Some(s) = child.try_wait()? {
            break s;
        }
        if timeout_ms > 0 && start.elapsed().as_millis() as u64 >= timeout_ms {
            let _ = Command::new("kill")
                .args(["-KILL", "--", &format!("-{}", child.id())])
                .stderr(Stdio::null())
                .status();
            let _ = child.kill();
            break child.wait()?;
        }
        std::thread::sleep(std::time::Duration::from_millis(2));
    };
    let _ = writer.join();
    let out = out_t.join().unwrap_or_default();
    let err = err_t.join().unwrap_or_default();
    let code = match status.code() {
        Some(c) => c as u64,
        None => {
            use std::os::unix::process::ExitStatusExt as _;
            128 + status.signal().unwrap_or(0) as u64
        }
    };
    Ok((
        code,
        String::from_utf8_lossy(&out).into_owned(),
        String::from_utf8_lossy(&err).into_owned(),
    ))
}

/// The error with which `IO.exit` stops the machine: this prefix, then the
/// code. `exit_code` reads it.
pub const EXIT: &str = "\u{0}exit:";

/// The code of an error that is an `IO.exit`.
pub fn exit_code(e: &str) -> Option<u8> {
    e.strip_prefix(EXIT).and_then(|c| c.parse().ok())
}

/// The error codes of `IO.ErrorKind` (lib/core/IO.lee, runtime/lee.c).
fn io_code(e: &std::io::Error) -> u64 {
    use std::io::ErrorKind as K;
    match e.kind() {
        K::NotFound => 1,
        K::PermissionDenied => 2,
        K::AlreadyExists => 3,
        K::IsADirectory => 4,
        K::NotADirectory => 5,
        K::DirectoryNotEmpty => 6,
        _ => 7,
    }
}

pub type RResult<T> = Result<T, String>;

const POW_MAX_BITS: u64 = 1 << 32;

impl Machine {
    pub fn new(out: Box<dyn Write>) -> Self {
        Machine {
            codes: Vec::new(),
            consts: Vec::new(),
            globals: Vec::new(),
            global_names: Vec::new(),
            stack: Vec::new(),
            frames: Vec::new(),
            out,
            args: Vec::new(),
            io_err: (0, String::new()),
            proc: (0, String::new()),
            socks: std::collections::HashMap::new(),
            pending: std::collections::HashMap::new(),
            next_sock: 3,
            peer: String::new(),
            children: std::collections::HashMap::new(),
            next_child: 1,
        }
    }

    fn new_sock(&mut self, sk: Sock) -> Value {
        let id = self.next_sock;
        self.next_sock += 1;
        self.socks.insert(id, sk);
        Value::Nat(id)
    }

    /// The socket primitives: the result, or the error and the value to
    /// return with it.
    fn net_prim(&mut self, p: Prim, base: usize) -> Result<Value, (std::io::Error, Value)> {
        use std::io::{Read as _, Write as _};
        use std::net::ToSocketAddrs as _;
        let bad = |m: &str| std::io::Error::other(m.to_string());
        let empty_arr = || Value::Array(Rc::new(Vec::new()));
        let arg_err = |e: String| (bad(&e), Value::Tag(0));
        let addr = |h: &str, port: u64| -> std::io::Result<std::net::SocketAddr> {
            (h, port as u16)
                .to_socket_addrs()?
                .next()
                .ok_or_else(|| std::io::Error::other("no address for host"))
        };
        match p {
            Prim::NetConnect | Prim::NetListen | Prim::UdpBind => {
                let h = self.str_arg(base, 0).map_err(arg_err)?;
                let port = self.u64_arg(base, 1).map_err(arg_err)?;
                let a = addr(&h, port).map_err(|e| (e, Value::Nat(0)))?;
                let sk = match p {
                    // Every address of the host in turn (`localhost` may
                    // resolve to ::1 first while the server is on 127.0.0.1).
                    Prim::NetConnect => {
                        std::net::TcpStream::connect((h.as_str(), port as u16)).map(Sock::Stream)
                    }
                    Prim::NetListen => std::net::TcpListener::bind(a).map(Sock::Listener),
                    _ => std::net::UdpSocket::bind(a).map(Sock::Udp),
                }
                .map_err(|e| (e, Value::Nat(0)))?;
                Ok(self.new_sock(sk))
            }
            Prim::TlsConnect => {
                let h = self.str_arg(base, 0).map_err(arg_err)?;
                let port = self.u64_arg(base, 1).map_err(arg_err)?;
                let ca = self.str_arg(base, 2).map_err(arg_err)?;
                let port =
                    u16::try_from(port).map_err(|_| (bad("port out of range"), Value::Nat(0)))?;
                let s = crate::tls::connect(&h, port, &ca).map_err(|e| (e, Value::Nat(0)))?;
                Ok(self.new_sock(Sock::Tls(crate::tls::Stream::Client(Box::new(s)))))
            }
            Prim::TlsListen => {
                let h = self.str_arg(base, 0).map_err(arg_err)?;
                let port = self.u64_arg(base, 1).map_err(arg_err)?;
                let cert = self.str_arg(base, 2).map_err(arg_err)?;
                let key = self.str_arg(base, 3).map_err(arg_err)?;
                let cfg = crate::tls::server_config(&cert, &key).map_err(|e| (e, Value::Nat(0)))?;
                let a = addr(&h, port).map_err(|e| (e, Value::Nat(0)))?;
                let l = std::net::TcpListener::bind(a).map_err(|e| (e, Value::Nat(0)))?;
                Ok(self.new_sock(Sock::TlsListener(l, cfg)))
            }
            Prim::NetAccept => {
                let id = self.u64_arg(base, 0).map_err(arg_err)?;
                let r = match (self.pending.remove(&id), self.socks.get(&id)) {
                    (Some(c), _) => Ok(c),
                    (None, Some(Sock::Listener(l) | Sock::TlsListener(l, _))) => l.accept(),
                    _ => Err(bad("not a listening socket")),
                };
                let (st, a) = r.map_err(|e| (e, Value::Nat(0)))?;
                self.peer = a.to_string();
                if let Some(Sock::TlsListener(_, cfg)) = self.socks.get(&id) {
                    let s = crate::tls::accept(cfg, st).map_err(|e| (e, Value::Nat(0)))?;
                    return Ok(self.new_sock(Sock::Tls(crate::tls::Stream::Server(Box::new(s)))));
                }
                Ok(self.new_sock(Sock::Stream(st)))
            }
            Prim::NetSend | Prim::UdpSendTo => {
                let id = self.u64_arg(base, 0).map_err(arg_err)?;
                let k = if p == Prim::NetSend { 1 } else { 3 };
                let a = self.array_arg(base, k).map_err(arg_err)?;
                let bytes: Vec<u8> = a
                    .iter()
                    .map(|v| if let Value::Nat(n) = v { *n as u8 } else { 0 })
                    .collect();
                let r = if p == Prim::NetSend {
                    match self.socks.get_mut(&id) {
                        Some(Sock::Stream(st)) => st.write_all(&bytes).map(|_| bytes.len()),
                        Some(Sock::Tls(t)) => t.send(&bytes).map(|_| bytes.len()),
                        _ => Err(bad("not a connected socket")),
                    }
                } else {
                    let h = self.str_arg(base, 1).map_err(arg_err)?;
                    let port = self.u64_arg(base, 2).map_err(arg_err)?;
                    let to = addr(&h, port).map_err(|e| (e, Value::Nat(0)))?;
                    match self.socks.get(&id) {
                        Some(Sock::Udp(u)) => u.send_to(&bytes, to),
                        _ => Err(bad("not a UDP socket")),
                    }
                };
                r.map(|n| Value::Nat(n as u64))
                    .map_err(|e| (e, Value::Nat(0)))
            }
            Prim::NetRecv | Prim::UdpRecvFrom => {
                let id = self.u64_arg(base, 0).map_err(arg_err)?;
                let max = (self.u64_arg(base, 1).map_err(arg_err)? as usize).clamp(1, 1 << 20);
                let mut buf = vec![0u8; max];
                let r = match (p, self.socks.get_mut(&id)) {
                    (Prim::NetRecv, Some(Sock::Stream(st))) => st.read(&mut buf),
                    (Prim::NetRecv, Some(Sock::Tls(t))) => t.recv(&mut buf),
                    (Prim::UdpRecvFrom, Some(Sock::Udp(u))) => {
                        u.recv_from(&mut buf).map(|(n, a)| {
                            self.peer = a.to_string();
                            n
                        })
                    }
                    _ => Err(bad("not a socket for this operation")),
                };
                let n = r.map_err(|e| (e, empty_arr()))?;
                Ok(Value::Array(Rc::new(
                    buf[..n].iter().map(|b| Value::Nat(*b as u64)).collect(),
                )))
            }
            Prim::NetClose => {
                let id = self.u64_arg(base, 0).map_err(arg_err)?;
                self.pending.remove(&id);
                match self.socks.remove(&id) {
                    Some(Sock::Stream(st)) => {
                        let _ = st.shutdown(std::net::Shutdown::Both);
                    }
                    Some(Sock::Tls(mut t)) => t.close(),
                    _ => {}
                }
                Ok(Value::Tag(0))
            }
            Prim::NetLocalPort => {
                let id = self.u64_arg(base, 0).map_err(arg_err)?;
                let a = match self.socks.get(&id) {
                    Some(Sock::Listener(l) | Sock::TlsListener(l, _)) => l.local_addr(),
                    Some(Sock::Stream(st)) => st.local_addr(),
                    Some(Sock::Tls(t)) => t.tcp().local_addr(),
                    Some(Sock::Udp(u)) => u.local_addr(),
                    None => Err(bad("not a socket")),
                };
                a.map(|a| Value::Nat(a.port() as u64))
                    .map_err(|e| (e, Value::Nat(0)))
            }
            Prim::NetPeer => Ok(Value::string(&self.peer)),
            Prim::NetPoll => {
                // Readable within `ms` milliseconds: data, the end of the
                // stream, an error, or (a listener) a connection to accept.
                let id = self.u64_arg(base, 0).map_err(arg_err)?;
                let ms = self.u64_arg(base, 1).map_err(arg_err)?;
                let deadline = std::time::Instant::now() + std::time::Duration::from_millis(ms);
                loop {
                    if self.pending.contains_key(&id) {
                        return Ok(Value::bool(true));
                    }
                    let mut one = [0u8; 1];
                    let ready = match self.socks.get_mut(&id) {
                        Some(Sock::Tls(t)) => {
                            t.buffered()
                                || {
                                    let st = t.tcp();
                                    let _ = st.set_nonblocking(true);
                                    let r = st.peek(&mut one);
                                    let _ = st.set_nonblocking(false);
                                    !matches!(r, Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock)
                                }
                        }
                        Some(Sock::Stream(st)) => {
                            let _ = st.set_nonblocking(true);
                            let r = st.peek(&mut one);
                            let _ = st.set_nonblocking(false);
                            !matches!(r, Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock)
                        }
                        Some(Sock::Udp(u)) => {
                            let _ = u.set_nonblocking(true);
                            let r = u.peek_from(&mut one);
                            let _ = u.set_nonblocking(false);
                            !matches!(r, Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock)
                        }
                        Some(Sock::Listener(l) | Sock::TlsListener(l, _)) => {
                            let _ = l.set_nonblocking(true);
                            let r = l.accept();
                            let _ = l.set_nonblocking(false);
                            match r {
                                Ok((st, a)) => {
                                    let _ = st.set_nonblocking(false);
                                    self.pending.insert(id, (st, a));
                                    true
                                }
                                Err(e) => e.kind() != std::io::ErrorKind::WouldBlock,
                            }
                        }
                        None => return Err((bad("not a socket"), Value::bool(false))),
                    };
                    if ready {
                        return Ok(Value::bool(true));
                    }
                    if std::time::Instant::now() >= deadline {
                        return Ok(Value::bool(false));
                    }
                    std::thread::sleep(std::time::Duration::from_millis(1));
                }
            }
            _ => {
                let h = self.str_arg(base, 0).map_err(arg_err)?;
                let addrs = (h.as_str(), 0u16)
                    .to_socket_addrs()
                    .map_err(|e| (e, Value::list(Vec::new())))?;
                let mut v: Vec<String> = Vec::new();
                for a in addrs {
                    let s = a.ip().to_string();
                    if !v.contains(&s) {
                        v.push(s);
                    }
                }
                Ok(Value::list(v.iter().map(|s| Value::string(s)).collect()))
            }
        }
    }

    /// Calls `f` on `args` and runs it to the end.
    pub fn call(&mut self, f: Value, args: Vec<Value>) -> RResult<Value> {
        let floor = self.frames.len();
        match self.apply(f, args, Vec::new())? {
            Some(v) => Ok(v),
            None => self.exec(floor),
        }
    }

    /// Runs the constant code `code` (arity 0).
    pub fn run_code(&mut self, code: u32) -> RResult<Value> {
        let floor = self.frames.len();
        self.push_frame(code, Vec::new(), None, Vec::new());
        self.exec(floor)
    }

    fn push_frame(
        &mut self,
        code: u32,
        args: Vec<Value>,
        env: Option<Rc<Closure>>,
        after: Vec<Value>,
    ) {
        let base = self.stack.len();
        self.stack.extend(args);
        let n = self.codes[code as usize].nslots as usize;
        if self.stack.len() < base + n {
            self.stack.resize(base + n, Value::Erased);
        }
        self.frames.push(Frame {
            code,
            pc: 0,
            base,
            env,
            after,
        });
    }

    /// Enters closure `c` whose arguments are already on the stack from
    /// `base` on (no argument vector).
    fn enter(&mut self, c: Rc<Closure>, base: usize, after: Vec<Value>) {
        let code = c.code;
        let n = self.codes[code as usize].nslots as usize;
        if self.stack.len() < base + n {
            self.stack.resize(base + n, Value::Erased);
        }
        self.frames.push(Frame {
            code,
            pc: 0,
            base,
            env: Some(c),
            after,
        });
    }

    /// Enters the code of a closed closure (a global function: no free
    /// variables, so the frame needs no environment).
    fn enter_code(&mut self, code: u32, base: usize, after: Vec<Value>) {
        let n = self.codes[code as usize].nslots as usize;
        if self.stack.len() < base + n {
            self.stack.resize(base + n, Value::Erased);
        }
        self.frames.push(Frame {
            code,
            pc: 0,
            base,
            env: None,
            after,
        });
    }

    /// The primitive a code consists of (`build` makes one per prim).
    fn prim_body(&self, code: u32) -> Option<Prim> {
        match self.codes[code as usize].ops.as_slice() {
            [Op::Prim(p)] => Some(*p),
            _ => None,
        }
    }

    /// The closure `n` arguments below the top of the stack when it takes
    /// exactly `n` arguments.
    fn exact_closure(&self, n: usize) -> Option<usize> {
        let fpos = self.stack.len().checked_sub(n + 1)?;
        match &self.stack[fpos] {
            Value::Closure(c) if self.codes[c.code as usize].arity as usize == n => Some(fpos),
            _ => None,
        }
    }

    /// Applies `f`. `Some(v)` when the result is at hand, `None` when a frame
    /// was pushed and the result will be returned to the current one.
    fn apply(
        &mut self,
        mut f: Value,
        mut args: Vec<Value>,
        mut after: Vec<Value>,
    ) -> RResult<Option<Value>> {
        loop {
            match f {
                Value::Closure(c) => {
                    let ar = self.codes[c.code as usize].arity as usize;
                    if args.len() < ar {
                        let p = Value::Pap(Rc::new(Pap {
                            f: Value::Closure(c),
                            args,
                        }));
                        if after.is_empty() {
                            return Ok(Some(p));
                        }
                        f = p;
                        args = std::mem::take(&mut after);
                        continue;
                    }
                    let mut extra = args.split_off(ar);
                    extra.append(&mut after);
                    let code = c.code;
                    self.push_frame(code, args, Some(c), extra);
                    return Ok(None);
                }
                Value::Pap(p) => {
                    let mut a = p.args.clone();
                    a.append(&mut args);
                    args = a;
                    f = p.f.clone();
                }
                Value::Erased => return Ok(Some(Value::Erased)),
                _ => return Err("runtime error: applying a value that is not a function".into()),
            }
        }
    }

    fn global(&mut self, g: u32) -> RResult<Value> {
        match &self.globals[g as usize] {
            Global::Ready(v) => Ok(v.clone()),
            Global::Caf(code) => {
                let code = *code;
                self.globals[g as usize] = Global::Running;
                let v = self.run_code(code)?;
                self.globals[g as usize] = Global::Ready(v.clone());
                Ok(v)
            }
            Global::Running => Err(format!(
                "runtime error: `{}` depends on its own value",
                self.global_names[g as usize]
            )),
        }
    }

    fn exec(&mut self, floor: usize) -> RResult<Value> {
        // The current frame's code, pc and base live in locals; `pc` is
        // saved to the frame before a call, and the locals are reloaded
        // (`dirty`) whenever the top frame may have changed.
        let (mut fi, mut code, mut pc, mut base) = (0usize, 0usize, 0u32, 0usize);
        let mut dirty = true;
        loop {
            if dirty {
                fi = self.frames.len() - 1;
                let f = &self.frames[fi];
                (code, pc, base) = (f.code as usize, f.pc, f.base);
                dirty = false;
            }
            let op = self.codes[code].ops[pc as usize];
            pc += 1;
            let ret = match op {
                Op::Local(s) => {
                    let v = self.stack[base + s as usize].clone();
                    self.stack.push(v);
                    None
                }
                Op::Move(s) => {
                    let v = std::mem::replace(&mut self.stack[base + s as usize], Value::Erased);
                    self.stack.push(v);
                    None
                }
                Op::Free(i) => {
                    let v = self.frames[fi].env.as_ref().unwrap().env[i as usize].clone();
                    self.stack.push(v);
                    None
                }
                Op::Global(g) => {
                    let v = self.global(g)?;
                    self.stack.push(v);
                    None
                }
                Op::Const(k) => {
                    self.stack.push(self.consts[k as usize].clone());
                    None
                }
                Op::Erased => {
                    self.stack.push(Value::Erased);
                    None
                }
                Op::Closure { code, nfree } => {
                    let env = self.stack.split_off(self.stack.len() - nfree as usize);
                    self.stack
                        .push(Value::Closure(Rc::new(Closure { code, env })));
                    None
                }
                Op::Ctor { tag, n } => {
                    let fields = self.stack.split_off(self.stack.len() - n as usize);
                    self.stack.push(Value::ctor(tag, fields));
                    None
                }
                Op::Call(n) if self.exact_closure(n as usize).is_some() => {
                    // Fast path: the arguments stay where they are.
                    let fpos = self.stack.len() - n as usize - 1;
                    let Value::Closure(c) = self.stack.remove(fpos) else {
                        unreachable!()
                    };
                    if let Some(p) = self.prim_body(c.code) {
                        // A primitive runs on its arguments in place.
                        self.frames[fi].pc = pc;
                        let v = self.prim(p, fpos)?;
                        self.stack.truncate(fpos);
                        self.stack.push(v);
                        continue;
                    }
                    self.frames[fi].pc = pc;
                    self.enter(c, fpos, Vec::new());
                    dirty = true;
                    None
                }
                Op::TailCall(n) if self.exact_closure(n as usize).is_some() => {
                    let n = n as usize;
                    let fpos = self.stack.len() - n - 1;
                    let Value::Closure(c) = std::mem::replace(&mut self.stack[fpos], Value::Erased)
                    else {
                        unreachable!()
                    };
                    if let Some(p) = self.prim_body(c.code) {
                        let v = self.prim(p, fpos + 1)?;
                        let fr = self.frames.pop().unwrap();
                        self.stack.truncate(fr.base);
                        dirty = true;
                        Some((v, fr.after, true))
                    } else {
                        let fr = self.frames.pop().unwrap();
                        // Move the arguments down to the frame's base (each
                        // source lies above every earlier destination).
                        for i in 0..n {
                            self.stack.swap(fr.base + i, fpos + 1 + i);
                        }
                        self.stack.truncate(fr.base + n);
                        self.enter(c, fr.base, fr.after);
                        dirty = true;
                        None
                    }
                }
                Op::CallG { g, n } | Op::TailCallG { g, n } => {
                    let tail = matches!(op, Op::TailCallG { .. });
                    let n = n as usize;
                    let fpos = self.stack.len() - n;
                    let known = match &self.globals[g as usize] {
                        Global::Ready(Value::Closure(c))
                            if self.codes[c.code as usize].arity as usize == n =>
                        {
                            Some(c.code)
                        }
                        _ => None,
                    };
                    match known {
                        Some(cid) => match (self.prim_body(cid), tail) {
                            (Some(p), false) => {
                                self.frames[fi].pc = pc;
                                let v = self.prim(p, fpos)?;
                                self.stack.truncate(fpos);
                                self.stack.push(v);
                                None
                            }
                            (Some(p), true) => {
                                let v = self.prim(p, fpos)?;
                                let fr = self.frames.pop().unwrap();
                                self.stack.truncate(fr.base);
                                dirty = true;
                                Some((v, fr.after, true))
                            }
                            (None, false) => {
                                self.frames[fi].pc = pc;
                                self.enter_code(cid, fpos, Vec::new());
                                dirty = true;
                                None
                            }
                            (None, true) => {
                                let fr = self.frames.pop().unwrap();
                                for i in 0..n {
                                    self.stack.swap(fr.base + i, fpos + i);
                                }
                                self.stack.truncate(fr.base + n);
                                self.enter_code(cid, fr.base, fr.after);
                                dirty = true;
                                None
                            }
                        },
                        None => {
                            self.frames[fi].pc = pc;
                            let f = self.global(g)?;
                            let args = self.stack.split_off(fpos);
                            if tail {
                                let fr = self.frames.pop().unwrap();
                                self.stack.truncate(fr.base);
                                dirty = true;
                                self.apply(f, args, fr.after)?
                                    .map(|v| (v, Vec::new(), true))
                            } else {
                                if let Some(v) = self.apply(f, args, Vec::new())? {
                                    self.stack.push(v);
                                } else {
                                    dirty = true;
                                }
                                None
                            }
                        }
                    }
                }
                Op::Call(n) => {
                    let args = self.stack.split_off(self.stack.len() - n as usize);
                    let f = self.stack.pop().unwrap();
                    self.frames[fi].pc = pc;
                    if let Some(v) = self.apply(f, args, Vec::new())? {
                        self.stack.push(v);
                    } else {
                        dirty = true;
                    }
                    None
                }
                Op::TailCall(n) => {
                    let args = self.stack.split_off(self.stack.len() - n as usize);
                    let f = self.stack.pop().unwrap();
                    let fr = self.frames.pop().unwrap();
                    self.stack.truncate(fr.base);
                    dirty = true;
                    self.apply(f, args, fr.after)?
                        .map(|v| (v, Vec::new(), true))
                }
                Op::Ret => {
                    let v = self.stack.pop().unwrap();
                    let fr = self.frames.pop().unwrap();
                    self.stack.truncate(fr.base);
                    Some((v, fr.after, true))
                }
                Op::Store(s) => {
                    let v = self.stack.pop().unwrap();
                    self.stack[base + s as usize] = v;
                    None
                }
                Op::Case(t) if matches!(self.stack.last(), Some(Value::Nat(_))) => {
                    // Fast path: `zero` or `succ (n - 1)` on a machine word.
                    let Some(Value::Nat(n)) = self.stack.pop() else {
                        unreachable!()
                    };
                    let tag = (n != 0) as usize;
                    let Some(arm) = self.codes[code].tables[t as usize].get(tag) else {
                        return Err("runtime error: constructor out of range".into());
                    };
                    let (apc, dst, nf) = (arm.pc, base + arm.base as usize, arm.nfields);
                    if n != 0 && nf > 0 {
                        self.stack[dst] = Value::Nat(n - 1);
                    }
                    pc = apc;
                    None
                }
                Op::Case(t)
                    if matches!(self.stack.last(), Some(Value::Ctor(_) | Value::Tag(_))) =>
                {
                    // Fast path: fields go straight into their slots, moved
                    // out of an unshared cell.
                    let v = self.stack.pop().unwrap();
                    let tag = match &v {
                        Value::Ctor(c) => c.tag,
                        Value::Tag(t) => *t,
                        _ => unreachable!(),
                    };
                    let Some(arm) = self.codes[code].tables[t as usize].get(tag as usize) else {
                        return Err("runtime error: constructor out of range".into());
                    };
                    let (apc, dst) = (arm.pc, base + arm.base as usize);
                    if let Value::Ctor(mut rc) = v {
                        if let Some(c) = Rc::get_mut(&mut rc) {
                            for (i, f) in std::mem::take(&mut c.fields).into_iter().enumerate() {
                                self.stack[dst + i] = f;
                            }
                        } else {
                            for (i, f) in rc.fields.iter().enumerate() {
                                self.stack[dst + i] = f.clone();
                            }
                        }
                    }
                    pc = apc;
                    None
                }
                Op::Case(t) => {
                    let v = self.stack.pop().unwrap();
                    let table = &self.codes[code].tables[t as usize];
                    let (tag, fields) = match &v {
                        Value::Erased => {
                            // A proof of a proposition with one constructor.
                            let Some(arm) = table.first() else {
                                return Err("runtime error: reached an impossible case".into());
                            };
                            (0, vec![Value::Erased; arm.nfields as usize])
                        }
                        _ => v
                            .view()
                            .ok_or("runtime error: case on a value that is not data")?,
                    };
                    let Some(arm) = table.get(tag as usize) else {
                        return Err("runtime error: constructor out of range".into());
                    };
                    let (apc, abase) = (arm.pc, arm.base as usize);
                    for (i, f) in fields.into_iter().enumerate() {
                        self.stack[base + abase + i] = f;
                    }
                    pc = apc;
                    None
                }
                Op::Jump(p) => {
                    pc = p;
                    None
                }
                Op::Panic(k) => {
                    let msg = self.consts[k as usize]
                        .to_string_value()
                        .unwrap_or_default();
                    return Err(format!("runtime error: {msg}"));
                }
                Op::Prim(p) => {
                    let v = self.prim(p, base)?;
                    let fr = self.frames.pop().unwrap();
                    self.stack.truncate(fr.base);
                    Some((v, fr.after, true))
                }
            };
            // A frame returned `v`: apply it to pending arguments, then hand
            // it to the caller.
            if let Some((mut v, after, _)) = ret {
                dirty = true;
                if !after.is_empty() {
                    match self.apply(v, after, Vec::new())? {
                        Some(v2) => v = v2,
                        None => continue,
                    }
                }
                if self.frames.len() == floor {
                    return Ok(v);
                }
                self.stack.push(v);
            }
        }
    }

    fn u64_arg(&self, base: usize, i: usize) -> RResult<u64> {
        if let Value::Nat(n) = &self.stack[base + i] {
            return Ok(*n);
        }
        self.nat_arg(base, i)?
            .to_u64()
            .ok_or_else(|| "runtime error: an address does not fit in 64 bits".to_string())
    }

    fn nat_arg(&self, base: usize, i: usize) -> RResult<BigNat> {
        self.stack[base + i]
            .to_big()
            .ok_or_else(|| "runtime error: expected a number".to_string())
    }

    /// Moves an argument out of the frame, so that a value used once is
    /// not shared.
    fn take(&mut self, base: usize, i: usize) -> Value {
        std::mem::replace(&mut self.stack[base + i], Value::Erased)
    }

    fn array_arg(&mut self, base: usize, i: usize) -> RResult<Rc<Vec<Value>>> {
        self.take(base, i)
            .into_array()
            .ok_or_else(|| "runtime error: expected an array".to_string())
    }

    fn index_arg(&self, base: usize, i: usize) -> Option<usize> {
        match &self.stack[base + i] {
            Value::Nat(n) => usize::try_from(*n).ok(),
            _ => None,
        }
    }

    fn str_arg(&self, base: usize, i: usize) -> RResult<String> {
        self.stack[base + i]
            .to_string_value()
            .ok_or_else(|| "runtime error: expected a string".to_string())
    }

    /// A `Float`'s bits: the low 64 bits of the number.
    fn bits_arg(&self, base: usize, i: usize) -> RResult<u64> {
        match &self.stack[base + i] {
            Value::Nat(n) => Ok(*n),
            _ => Ok(self.nat_arg(base, i)?.low_u64()),
        }
    }

    fn str_list_arg(&self, base: usize, i: usize) -> RResult<Vec<String>> {
        self.stack[base + i]
            .list_items()
            .and_then(|xs| xs.iter().map(|x| x.to_string_value()).collect())
            .ok_or_else(|| "runtime error: expected a list of strings".to_string())
    }

    fn prim(&mut self, p: Prim, base: usize) -> RResult<Value> {
        // Fast paths on machine words.
        if let (Value::Nat(a), Some(Value::Nat(b))) = (&self.stack[base], self.stack.get(base + 1))
        {
            let (a, b) = (*a, *b);
            let fast = match p {
                Prim::NatAdd => a.checked_add(b).map(Value::Nat),
                Prim::NatSub => Some(Value::Nat(a.saturating_sub(b))),
                Prim::NatMul => a.checked_mul(b).map(Value::Nat),
                Prim::NatDiv => Some(Value::Nat(a.checked_div(b).unwrap_or(0))),
                Prim::NatMod => Some(Value::Nat(if b == 0 { a } else { a % b })),
                Prim::NatBeq => Some(Value::bool(a == b)),
                Prim::NatBle => Some(Value::bool(a <= b)),
                Prim::NatDecEq => Some(Value::Tag((a == b) as u32)),
                Prim::NatLand => Some(Value::Nat(a & b)),
                Prim::NatLor => Some(Value::Nat(a | b)),
                Prim::NatXor => Some(Value::Nat(a ^ b)),
                Prim::NatShr => Some(Value::Nat(if b >= 64 { 0 } else { a >> b })),
                Prim::NatShl if b < 64 && (a == 0 || a.leading_zeros() as u64 >= b) => {
                    Some(Value::Nat(a << b))
                }
                _ => None,
            };
            if let Some(v) = fast {
                return Ok(v);
            }
        }
        Ok(match p {
            Prim::NatAdd => Value::nat(self.nat_arg(base, 0)?.add(&self.nat_arg(base, 1)?)),
            Prim::NatSub => Value::nat(self.nat_arg(base, 0)?.sub(&self.nat_arg(base, 1)?)),
            Prim::NatMul => Value::nat(self.nat_arg(base, 0)?.mul(&self.nat_arg(base, 1)?)),
            Prim::NatDiv => Value::nat(self.nat_arg(base, 0)?.divmod(&self.nat_arg(base, 1)?).0),
            Prim::NatMod => Value::nat(self.nat_arg(base, 0)?.divmod(&self.nat_arg(base, 1)?).1),
            Prim::NatPow => match self
                .nat_arg(base, 0)?
                .pow(&self.nat_arg(base, 1)?, POW_MAX_BITS)
            {
                Some(n) => Value::nat(n),
                None => return Err("runtime error: `Nat.pow` result too large".into()),
            },
            Prim::NatBeq => Value::bool(self.nat_arg(base, 0)? == self.nat_arg(base, 1)?),
            Prim::NatBle => Value::bool(self.nat_arg(base, 0)? <= self.nat_arg(base, 1)?),
            // `Decidable`'s proof field is dropped (erase.rs): a tag.
            Prim::NatDecEq => Value::Tag((self.nat_arg(base, 0)? == self.nat_arg(base, 1)?) as u32),
            Prim::NatSucc => match self.stack[base] {
                Value::Nat(a) if a < u64::MAX => Value::Nat(a + 1),
                _ => Value::nat(self.nat_arg(base, 0)?.add(&BigNat::from_u64(1))),
            },
            Prim::NatRepr => Value::string(&self.nat_arg(base, 0)?.to_string()),
            Prim::NatLand => Value::nat(self.nat_arg(base, 0)?.and(&self.nat_arg(base, 1)?)),
            Prim::NatLor => Value::nat(self.nat_arg(base, 0)?.or(&self.nat_arg(base, 1)?)),
            Prim::NatXor => Value::nat(self.nat_arg(base, 0)?.xor(&self.nat_arg(base, 1)?)),
            Prim::NatShl | Prim::NatShr => {
                let a = self.nat_arg(base, 0)?;
                let k = self.nat_arg(base, 1)?;
                match (p, k.to_u64()) {
                    (Prim::NatShr, Some(k)) => Value::nat(a.shr(k)),
                    (Prim::NatShr, None) => Value::Nat(0),
                    (_, Some(k)) if a.is_zero() || a.bits().saturating_add(k) <= POW_MAX_BITS => {
                        Value::nat(a.shl(k))
                    }
                    (_, _) if a.is_zero() => Value::Nat(0),
                    _ => return Err("runtime error: `Nat.shiftLeft` result too large".into()),
                }
            }
            Prim::ArrayOfList => {
                let l = self.take(base, 1);
                let items = l.list_items().ok_or("runtime error: expected a list")?;
                Value::Array(Rc::new(items))
            }
            Prim::ArrayEmpty => Value::Array(Rc::new(Vec::new())),
            Prim::ArraySize => Value::Nat(self.array_arg(base, 1)?.len() as u64),
            // get! (α, inst, a, i)
            Prim::ArrayGet => {
                let a = self.array_arg(base, 2)?;
                match self.index_arg(base, 3).and_then(|i| a.get(i)) {
                    Some(v) => v.clone(),
                    None => return Err("panic: Array.get!: index out of bounds".into()),
                }
            }
            // getD (α, a, i, d)
            Prim::ArrayGetD => {
                let a = self.array_arg(base, 1)?;
                match self.index_arg(base, 2).and_then(|i| a.get(i)) {
                    Some(v) => v.clone(),
                    None => self.take(base, 3),
                }
            }
            Prim::ArrayGetOpt => {
                let a = self.array_arg(base, 1)?;
                match self.index_arg(base, 2).and_then(|i| a.get(i)) {
                    Some(v) => Value::ctor(1, vec![v.clone()]),
                    None => Value::Tag(0),
                }
            }
            Prim::ArraySet => {
                let mut a = self.array_arg(base, 1)?;
                let v = self.take(base, 3);
                if let Some(i) = self.index_arg(base, 2) {
                    if i < a.len() {
                        // In place when this is the only reference.
                        Rc::make_mut(&mut a)[i] = v;
                    }
                }
                Value::Array(a)
            }
            Prim::ArrayPush => {
                let mut a = self.array_arg(base, 1)?;
                let v = self.take(base, 2);
                Rc::make_mut(&mut a).push(v);
                Value::Array(a)
            }
            Prim::FArrOfArray | Prim::FArrToArray => Value::Array(self.array_arg(base, 0)?),
            Prim::FArrSize => Value::Nat(self.array_arg(base, 0)?.len() as u64),
            Prim::FArrGet => {
                let a = self.array_arg(base, 0)?;
                match self.index_arg(base, 1).and_then(|i| a.get(i)) {
                    Some(v) => v.clone(),
                    None => return Err("panic: FloatArray.get!: index out of bounds".into()),
                }
            }
            Prim::FArrSet => {
                let mut a = self.array_arg(base, 0)?;
                let v = self.take(base, 2);
                if let Some(i) = self.index_arg(base, 1) {
                    if i < a.len() {
                        Rc::make_mut(&mut a)[i] = v;
                    }
                }
                Value::Array(a)
            }
            Prim::FArrPush => {
                let mut a = self.array_arg(base, 0)?;
                let v = self.take(base, 1);
                Rc::make_mut(&mut a).push(v);
                Value::Array(a)
            }
            Prim::FArrPop => {
                let mut a = self.array_arg(base, 0)?;
                Rc::make_mut(&mut a).pop();
                Value::Array(a)
            }
            Prim::ArrayPop => {
                let mut a = self.array_arg(base, 1)?;
                Rc::make_mut(&mut a).pop();
                Value::Array(a)
            }
            Prim::StrAppend => {
                let a = self.take(base, 0);
                let b = self.str_arg(base, 1)?;
                // In place when the left string is not shared.
                let mut a = match a {
                    Value::Str(s) => s,
                    v => Rc::new(
                        v.to_string_value()
                            .ok_or("runtime error: expected a string")?,
                    ),
                };
                Rc::make_mut(&mut a).push_str(&b);
                Value::Str(a)
            }
            Prim::StrPush => {
                let a = self.take(base, 0);
                let c = self.stack[base + 1]
                    .to_char()
                    .ok_or("runtime error: expected a char")?;
                let mut a = match a {
                    Value::Str(s) => s,
                    v => Rc::new(
                        v.to_string_value()
                            .ok_or("runtime error: expected a string")?,
                    ),
                };
                Rc::make_mut(&mut a).push(c);
                Value::Str(a)
            }
            Prim::StrLength => Value::Nat(self.str_arg(base, 0)?.chars().count() as u64),
            Prim::StrToList => Value::char_list(&self.str_arg(base, 0)?),
            Prim::StrOfList => {
                let items = self.stack[base]
                    .list_items()
                    .ok_or("runtime error: expected a list")?;
                let mut out = String::new();
                for c in items {
                    out.push(c.to_char().ok_or("runtime error: expected a char")?);
                }
                Value::string(&out)
            }
            Prim::StrSingleton => {
                let c = self.stack[base]
                    .to_char()
                    .ok_or("runtime error: expected a char")?;
                Value::string(&c.to_string())
            }
            Prim::StrBeq => Value::bool(self.str_arg(base, 0)? == self.str_arg(base, 1)?),
            Prim::StrGetOpt => {
                let s = self.str_arg(base, 0)?;
                match self.index_arg(base, 1).and_then(|i| s.chars().nth(i)) {
                    Some(c) => Value::ctor(1, vec![Value::Nat(c as u64)]),
                    None => Value::Tag(0),
                }
            }
            Prim::StrTake | Prim::StrDrop => {
                let s = self.str_arg(base, 0)?;
                let n = self.index_arg(base, 1).unwrap_or(usize::MAX);
                let r: String = if p == Prim::StrTake {
                    s.chars().take(n).collect()
                } else {
                    s.chars().skip(n).collect()
                };
                Value::string(&r)
            }
            Prim::StrExtract => {
                let s = self.str_arg(base, 0)?;
                let b = self.index_arg(base, 1).unwrap_or(usize::MAX);
                let e = self.index_arg(base, 2).unwrap_or(usize::MAX);
                let r: String = s.chars().skip(b).take(e.saturating_sub(b)).collect();
                Value::string(&r)
            }
            Prim::StrIsPrefixOf => {
                let p = self.str_arg(base, 0)?;
                Value::bool(self.str_arg(base, 1)?.starts_with(p.as_str()))
            }
            Prim::StringHash => {
                // The same function as `String.hashAux` in lib/core.
                let s = self.str_arg(base, 0)?;
                let mut h: u128 = 7;
                for c in s.chars() {
                    h = (h * 31 + c as u128) % 18446744073709551557;
                }
                Value::nat(BigNat::from_u64(h as u64))
            }
            Prim::Print | Prim::Println => {
                let s = self.str_arg(base, 0)?;
                let r = if p == Prim::Println {
                    writeln!(self.out, "{s}")
                } else {
                    write!(self.out, "{s}")
                };
                r.map_err(|e| format!("runtime error: {e}"))?;
                Value::Tag(0)
            }
            Prim::GetLine => {
                let _ = self.out.flush();
                let mut line = String::new();
                std::io::stdin()
                    .lock()
                    .read_line(&mut line)
                    .map_err(|e| format!("runtime error: {e}"))?;
                if line.ends_with('\n') {
                    line.pop();
                }
                Value::string(&line)
            }
            Prim::GetArgs => Value::list(self.args.iter().map(|a| Value::string(a)).collect()),
            Prim::ReadFile => {
                let path = self.str_arg(base, 0)?;
                let s = std::fs::read_to_string(&path)
                    .map_err(|e| format!("runtime error: cannot read {path}: {e}"))?;
                Value::string(&s)
            }
            Prim::WriteFile => {
                let path = self.str_arg(base, 0)?;
                let s = self.str_arg(base, 1)?;
                std::fs::write(&path, s)
                    .map_err(|e| format!("runtime error: cannot write {path}: {e}"))?;
                Value::Tag(0)
            }
            Prim::EPrint => {
                let s = self.str_arg(base, 0)?;
                let _ = self.out.flush();
                eprint!("{s}");
                Value::Tag(0)
            }
            Prim::Exit => {
                let code = self.u64_arg(base, 0)?.min(255);
                let _ = self.out.flush();
                return Err(format!("{EXIT}{code}"));
            }
            Prim::Errno => Value::Nat(self.io_err.0),
            Prim::Errmsg => Value::string(&self.io_err.1.clone()),
            Prim::EnvGet => {
                let name = self.str_arg(base, 0)?;
                match std::env::var(&name) {
                    Ok(v) => {
                        self.io_err = (0, String::new());
                        Value::string(&v)
                    }
                    Err(_) => {
                        self.io_err = (1, "not set".into());
                        Value::string("")
                    }
                }
            }
            Prim::CurrentDir => Value::string(
                &std::env::current_dir()
                    .map(|p| p.to_string_lossy().into_owned())
                    .unwrap_or_default(),
            ),
            Prim::MonoNanos => {
                let t = MONO_START.get_or_init(std::time::Instant::now).elapsed();
                Value::Nat(t.as_nanos() as u64)
            }
            Prim::UnixNanos => {
                let t = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map(|d| d.as_nanos() as u64)
                    .unwrap_or(0);
                Value::Nat(t)
            }
            Prim::Sleep => {
                let ms = self.u64_arg(base, 0).unwrap_or(u64::MAX);
                let _ = self.out.flush();
                std::thread::sleep(std::time::Duration::from_millis(ms));
                Value::Tag(0)
            }
            Prim::ProcRun => {
                let cmd = self.str_arg(base, 0)?;
                let args = self.str_list_arg(base, 1)?;
                let input = self.str_arg(base, 2)?;
                let cwd = self.str_arg(base, 3)?;
                let env = self.str_list_arg(base, 4)?;
                let timeout = self.u64_arg(base, 5).unwrap_or(0);
                let inherit = self.u64_arg(base, 6).unwrap_or(0) == 1;
                let _ = self.out.flush();
                match run_process(&cmd, &args, input, &cwd, &env, timeout, inherit) {
                    Ok((code, out, err)) => {
                        self.io_err = (0, String::new());
                        self.proc = (code, err);
                        Value::string(&out)
                    }
                    Err(e) => {
                        self.io_err = (io_code(&e), strip_os(&e.to_string()));
                        self.proc = (127, String::new());
                        Value::string("")
                    }
                }
            }
            Prim::ProcSpawn => {
                use std::process::{Command, Stdio};
                let cmd = self.str_arg(base, 0)?;
                let args = self.str_list_arg(base, 1)?;
                let cwd = self.str_arg(base, 2)?;
                let env = self.str_list_arg(base, 3)?;
                let _ = self.out.flush();
                let mut c = Command::new(&cmd);
                c.args(&args)
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::inherit());
                if !cwd.is_empty() {
                    c.current_dir(&cwd);
                }
                for kv in &env {
                    match kv.split_once('=') {
                        Some((k, v)) => c.env(k, v),
                        None => c.env_remove(kv),
                    };
                }
                match c.spawn() {
                    Ok(mut child) => {
                        let stdin = child.stdin.take();
                        let Some(out) = child.stdout.take() else {
                            return Err("runtime error: no pipe to the child".into());
                        };
                        let id = self.next_child;
                        self.next_child += 1;
                        self.children.insert(
                            id,
                            Spawned {
                                child,
                                stdin,
                                stdout: std::io::BufReader::new(out),
                            },
                        );
                        self.io_err = (0, String::new());
                        Value::Nat(id)
                    }
                    Err(e) => {
                        self.io_err = (io_code(&e), strip_os(&e.to_string()));
                        Value::Nat(0)
                    }
                }
            }
            Prim::ProcWrite => {
                let h = self.u64_arg(base, 0).unwrap_or(0);
                let text = self.str_arg(base, 1)?;
                let r = match self.children.get_mut(&h).and_then(|c| c.stdin.as_mut()) {
                    Some(w) => w.write_all(text.as_bytes()).and_then(|_| w.flush()),
                    None => Err(std::io::Error::other(
                        "no such child, or its input is closed",
                    )),
                };
                self.io_err = match r {
                    Ok(()) => (0, String::new()),
                    Err(e) => (io_code(&e), strip_os(&e.to_string())),
                };
                Value::Tag(0)
            }
            Prim::ProcReadLine => {
                let h = self.u64_arg(base, 0).unwrap_or(0);
                let mut line = Vec::new();
                let r = match self.children.get_mut(&h) {
                    Some(c) => c.stdout.read_until(b'\n', &mut line).map(|_| ()),
                    None => Err(std::io::Error::other("no such child")),
                };
                self.io_err = match r {
                    Ok(()) => (0, String::new()),
                    Err(e) => (io_code(&e), strip_os(&e.to_string())),
                };
                Value::string(&String::from_utf8_lossy(&line))
            }
            Prim::ProcCloseStdin => {
                let h = self.u64_arg(base, 0).unwrap_or(0);
                if let Some(c) = self.children.get_mut(&h) {
                    c.stdin = None;
                }
                Value::Tag(0)
            }
            Prim::ProcWait => {
                let h = self.u64_arg(base, 0).unwrap_or(0);
                match self.children.remove(&h) {
                    Some(mut c) => {
                        drop(c.stdin.take());
                        match c.child.wait() {
                            Ok(st) => {
                                self.io_err = (0, String::new());
                                Value::Nat(match st.code() {
                                    Some(k) => k as u64,
                                    None => {
                                        use std::os::unix::process::ExitStatusExt as _;
                                        128 + st.signal().unwrap_or(0) as u64
                                    }
                                })
                            }
                            Err(e) => {
                                self.io_err = (io_code(&e), strip_os(&e.to_string()));
                                Value::Nat(127)
                            }
                        }
                    }
                    None => {
                        self.io_err = (7, "no such child".into());
                        Value::Nat(127)
                    }
                }
            }
            Prim::ProcStatus => Value::Nat(self.proc.0),
            Prim::ProcStderr => Value::string(&self.proc.1.clone()),
            Prim::FloatOfSciPos | Prim::FloatOfSciNeg => {
                let e = match &self.stack[base + 1] {
                    Value::Nat(e) => *e,
                    _ => self.nat_arg(base, 1)?.to_u64().unwrap_or(u64::MAX),
                }
                .min(1_000_000);
                let neg = p == Prim::FloatOfSciNeg;
                let mw = match &self.stack[base] {
                    Value::Nat(m) => Some(*m),
                    _ => None,
                };
                let x: f64 = match mw {
                    // Clinger's fast path, as in the native runtime.
                    Some(mu) if mu < 1 << 53 && e <= 22 => {
                        let p10 = 10f64.powi(e as i32);
                        if neg {
                            mu as f64 / p10
                        } else {
                            mu as f64 * p10
                        }
                    }
                    _ => {
                        let m = self.nat_arg(base, 0)?;
                        let sign = if neg { "-" } else { "" };
                        format!("{m}e{sign}{e}").parse().unwrap_or(f64::NAN)
                    }
                };
                Value::Nat(float_bits(x))
            }
            Prim::FloatUn => {
                let op = self.u64_arg(base, 0)?;
                let a = f64::from_bits(self.bits_arg(base, 1)?);
                Value::Nat(float_bits(float_un(op, a)))
            }
            Prim::FloatBin => {
                let op = self.u64_arg(base, 0)?;
                let a = f64::from_bits(self.bits_arg(base, 1)?);
                let b = f64::from_bits(self.bits_arg(base, 2)?);
                Value::Nat(float_bin(op, a, b))
            }
            Prim::FloatToSci => {
                let a = f64::from_bits(self.bits_arg(base, 0)?);
                Value::string(&float_sci(a))
            }
            Prim::FsKind => {
                let path = self.str_arg(base, 0)?;
                let link =
                    std::fs::symlink_metadata(&path).is_ok_and(|m| m.file_type().is_symlink());
                Value::Nat(
                    match std::fs::metadata(&path) {
                        Ok(m) if m.is_file() => 1,
                        Ok(m) if m.is_dir() => 2,
                        Ok(_) => 3,
                        Err(_) => 0,
                    } + if link { 8 } else { 0 },
                )
            }
            Prim::RefNew => {
                let v = self.take(base, 1);
                Value::Cell(Rc::new(std::cell::RefCell::new(v)))
            }
            Prim::RefGet => match &self.stack[base + 1] {
                Value::Cell(c) => c.borrow().clone(),
                _ => return Err("runtime error: expected a reference".to_string()),
            },
            Prim::RefSet => {
                let v = self.take(base, 2);
                match &self.stack[base + 1] {
                    Value::Cell(c) => {
                        // The old value is dropped after the borrow ends.
                        let old = c.replace(v);
                        drop(old);
                    }
                    _ => return Err("runtime error: expected a reference".to_string()),
                }
                Value::Tag(0)
            }
            Prim::NetConnect
            | Prim::NetListen
            | Prim::NetAccept
            | Prim::NetSend
            | Prim::NetRecv
            | Prim::NetClose
            | Prim::NetLocalPort
            | Prim::UdpBind
            | Prim::UdpSendTo
            | Prim::UdpRecvFrom
            | Prim::NetPeer
            | Prim::NetPoll
            | Prim::TlsConnect
            | Prim::TlsListen
            | Prim::DnsResolve => {
                let r = self.net_prim(p, base);
                match r {
                    Ok(v) => {
                        self.io_err = (0, String::new());
                        v
                    }
                    Err((e, empty)) => {
                        let mut text = e.to_string();
                        if let Some(i) = text.find(" (os error") {
                            text.truncate(i);
                        }
                        self.io_err = (io_code(&e), text);
                        empty
                    }
                }
            }
            Prim::FsReadBytes | Prim::FsWriteBytes | Prim::FsReadRange => {
                let path = self.str_arg(base, 0)?;
                let r: std::io::Result<Value> = if p == Prim::FsReadRange {
                    use std::io::{Read as _, Seek as _};
                    let off = self.u64_arg(base, 1)?;
                    let len = self.u64_arg(base, 2)?;
                    std::fs::File::open(&path).and_then(|mut f| {
                        f.seek(std::io::SeekFrom::Start(off))?;
                        let mut b = Vec::new();
                        f.take(len).read_to_end(&mut b)?;
                        Ok(Value::Array(Rc::new(
                            b.into_iter().map(|x| Value::Nat(x as u64)).collect(),
                        )))
                    })
                } else if p == Prim::FsReadBytes {
                    std::fs::read(&path).map(|b| {
                        Value::Array(Rc::new(
                            b.into_iter().map(|x| Value::Nat(x as u64)).collect(),
                        ))
                    })
                } else {
                    let a = self.array_arg(base, 1)?;
                    let mut bytes = Vec::with_capacity(a.len());
                    for v in a.iter() {
                        match v {
                            Value::Nat(n) => bytes.push(*n as u8),
                            _ => return Err("fsWriteBytes: expected a byte".into()),
                        }
                    }
                    std::fs::write(&path, bytes).map(|_| Value::Tag(0))
                };
                match r {
                    Ok(v) => {
                        self.io_err = (0, String::new());
                        v
                    }
                    Err(e) => {
                        let mut text = e.to_string();
                        if let Some(i) = text.find(" (os error") {
                            text.truncate(i);
                        }
                        self.io_err = (io_code(&e), text);
                        if p != Prim::FsWriteBytes {
                            Value::Array(Rc::new(Vec::new()))
                        } else {
                            Value::Tag(0)
                        }
                    }
                }
            }
            Prim::FsRead
            | Prim::FsWrite
            | Prim::FsAppend
            | Prim::FsRemoveFile
            | Prim::FsRemoveDir
            | Prim::FsCreateDir
            | Prim::FsReadDir
            | Prim::FsRename => {
                use std::io::Write as _;
                let path = self.str_arg(base, 0)?;
                let r: std::io::Result<Value> = match p {
                    Prim::FsRead => std::fs::read(&path).and_then(|b| {
                        String::from_utf8(b)
                            .map(|s| Value::string(&s))
                            .map_err(|_| std::io::Error::other("not UTF-8 text"))
                    }),
                    Prim::FsWrite => {
                        let s = self.str_arg(base, 1)?;
                        std::fs::write(&path, s).map(|_| Value::Tag(0))
                    }
                    Prim::FsAppend => {
                        let s = self.str_arg(base, 1)?;
                        std::fs::OpenOptions::new()
                            .append(true)
                            .create(true)
                            .open(&path)
                            .and_then(|mut f| f.write_all(s.as_bytes()))
                            .map(|_| Value::Tag(0))
                    }
                    Prim::FsRemoveFile => std::fs::remove_file(&path).map(|_| Value::Tag(0)),
                    Prim::FsRemoveDir => std::fs::remove_dir(&path).map(|_| Value::Tag(0)),
                    Prim::FsCreateDir => std::fs::create_dir(&path).map(|_| Value::Tag(0)),
                    Prim::FsRename => {
                        let dst = self.str_arg(base, 1)?;
                        std::fs::rename(&path, dst).map(|_| Value::Tag(0))
                    }
                    _ => std::fs::read_dir(&path).and_then(|rd| {
                        let mut names = Vec::new();
                        for e in rd {
                            names.push(e?.file_name().to_string_lossy().into_owned());
                        }
                        names.sort();
                        Ok(Value::list(
                            names.iter().map(|n| Value::string(n)).collect(),
                        ))
                    }),
                };
                match r {
                    Ok(v) => {
                        self.io_err = (0, String::new());
                        v
                    }
                    Err(e) => {
                        let mut text = e.to_string();
                        if let Some(i) = text.find(" (os error") {
                            text.truncate(i);
                        }
                        self.io_err = (io_code(&e), text);
                        // The empty result: "" or `[]` or `()`.
                        if p == Prim::FsRead {
                            Value::string("")
                        } else {
                            Value::Tag(0)
                        }
                    }
                }
            }
            Prim::RawAlloc
            | Prim::RawFree
            | Prim::RawLoad64
            | Prim::RawLoad8
            | Prim::RawLoad16
            | Prim::RawLoad32 => {
                let a = self.u64_arg(base, 0)?;
                raw(p, a, 0)?
            }
            Prim::RawStore64 | Prim::RawStore8 | Prim::RawStore16 | Prim::RawStore32 => {
                let a = self.u64_arg(base, 0)?;
                let v = self.nat_arg(base, 1)?;
                // the value modulo 2^64 (or 2^8)
                let low = v.and(&BigNat::from_u64(u64::MAX)).to_u64().unwrap_or(0);
                raw(p, a, low)?
            }
            Prim::Panic => return Err(format!("panic: {}", self.str_arg(base, 2)?)),
            Prim::Ffi(i) => {
                let sig = crate::ffi::sig(i);
                let mut args = Vec::with_capacity(sig.args.len());
                let mut fns: Vec<Value> = Vec::new();
                for (k, c) in sig.args.iter().enumerate() {
                    if *c == b'f' {
                        // A Lee function: C gets a handle into `fns`.
                        fns.push(self.stack[base + k].clone());
                        args.push(crate::ffi::Arg::Num(fns.len() as u64));
                        continue;
                    }
                    if *c == b'g' {
                        args.push(crate::ffi::Arg::Float(f64::from_bits(
                            self.bits_arg(base, k)?,
                        )));
                        continue;
                    }
                    if *c == b'q' {
                        let items = self.stack[base + k]
                            .clone()
                            .into_array()
                            .ok_or_else(|| "runtime error: expected an array".to_string())?;
                        let mut ws = Vec::with_capacity(items.len());
                        for v in items.iter() {
                            ws.push(v.to_big().and_then(|n| n.to_u64()).ok_or_else(|| {
                                format!(
                                    "ffi: an array element passed to `{}` does not fit in 64 bits",
                                    crate::ffi::symbol(i)
                                )
                            })?);
                        }
                        args.push(crate::ffi::Arg::Words(ws));
                        continue;
                    }
                    if *c == b'd' {
                        let items = self.stack[base + k]
                            .clone()
                            .into_array()
                            .ok_or_else(|| "runtime error: expected a float array".to_string())?;
                        let mut fs = Vec::with_capacity(items.len());
                        for v in items.iter() {
                            let n = v
                                .to_big()
                                .ok_or_else(|| "runtime error: expected a float".to_string())?;
                            fs.push(f64::from_bits(n.low_u64()));
                        }
                        args.push(crate::ffi::Arg::Floats(fs));
                        continue;
                    }
                    if *c == b'b' || *c == b'p' {
                        let items = self.stack[base + k]
                            .clone()
                            .into_array()
                            .ok_or_else(|| "runtime error: expected an array".to_string())?;
                        let mut bytes = Vec::with_capacity(items.len());
                        for v in items.iter() {
                            let n = v
                                .to_big()
                                .and_then(|n| n.to_u64())
                                .ok_or_else(|| "runtime error: expected a byte".to_string())?;
                            bytes.push(n as u8);
                        }
                        args.push(if *c == b'p' {
                            crate::ffi::Arg::Ptr(bytes)
                        } else {
                            crate::ffi::Arg::Bytes(bytes)
                        });
                    } else if *c == b's' {
                        let s = self.str_arg(base, k)?;
                        let c = std::ffi::CString::new(s).map_err(|_| {
                            format!(
                                "ffi: a string passed to `{}` contains a NUL character",
                                crate::ffi::symbol(i)
                            )
                        })?;
                        args.push(crate::ffi::Arg::Str(c));
                    } else {
                        let v = self.nat_arg(base, k)?;
                        args.push(crate::ffi::Arg::Num(v.to_u64().ok_or_else(|| {
                            format!(
                                "ffi: an argument of `{}` does not fit in 64 bits",
                                crate::ffi::symbol(i)
                            )
                        })?));
                    }
                }
                // An effect may print: what Lee printed comes first.
                if sig.io {
                    self.out
                        .flush()
                        .map_err(|e| format!("runtime error: {e}"))?;
                }
                // Lee functions handed to C: `lee_callback` runs them here,
                // re-entering the VM; an error stops at the end of the call.
                let cb_err: std::rc::Rc<std::cell::RefCell<Option<String>>> = Default::default();
                let prev = if fns.is_empty() {
                    None
                } else {
                    let vm: *mut Self = self;
                    let err = cb_err.clone();
                    let fns = std::mem::take(&mut fns);
                    let h: crate::ffi::Handler = Box::new(move |f, xs| {
                        let Some(g) = fns.get((f as usize).wrapping_sub(1)).cloned() else {
                            *err.borrow_mut() = Some("ffi: `lee_callback` got a bad handle".into());
                            return 0;
                        };
                        let a = xs
                            .iter()
                            .map(|&x| Value::nat(lee_core::bignum::BigNat::from_u64(x)))
                            .collect();
                        // SAFETY: the VM is not used by this frame while the C
                        // function runs; the callback runs on this thread
                        // during that call.
                        match unsafe { &mut *vm }.call(g, a) {
                            Ok(v) => v.to_big().and_then(|n| n.to_u64()).unwrap_or(0),
                            Err(e) => {
                                err.borrow_mut().get_or_insert(e);
                                0
                            }
                        }
                    });
                    Some(crate::ffi::HANDLER.with(|c| c.borrow_mut().replace(h)))
                };
                let res = crate::ffi::call_with(i, &args);
                if let Some(p) = prev {
                    crate::ffi::HANDLER.with(|c| *c.borrow_mut() = p);
                }
                if let Some(e) = cb_err.borrow_mut().take() {
                    return Err(e);
                }
                match res? {
                    crate::ffi::Ret::Num(r) => Value::nat(lee_core::bignum::BigNat::from_u64(r)),
                    crate::ffi::Ret::Str(s) => Value::string(&s),
                    crate::ffi::Ret::Unit => Value::Tag(0),
                    crate::ffi::Ret::Bytes(b) => Value::Array(std::rc::Rc::new(
                        b.into_iter().map(|x| Value::Nat(x as u64)).collect(),
                    )),
                    crate::ffi::Ret::Words(w) => Value::Array(std::rc::Rc::new(
                        w.into_iter()
                            .map(|x| Value::nat(lee_core::bignum::BigNat::from_u64(x)))
                            .collect(),
                    )),
                    // A float array is a `Value::Array` of Floats (their bits).
                    crate::ffi::Ret::Floats(f) => Value::Array(std::rc::Rc::new(
                        f.into_iter()
                            .map(|x| {
                                Value::Nat(if x.is_nan() {
                                    0x7ff8_0000_0000_0000
                                } else {
                                    x.to_bits()
                                })
                            })
                            .collect(),
                    )),
                }
            }
        })
    }
}

extern "C" {
    fn calloc(n: usize, size: usize) -> *mut std::ffi::c_void;
    fn free(p: *mut std::ffi::c_void);
}

/// `Std.Raw`'s operations: unchecked, like C. An address of 0 is refused
/// rather than dereferenced; other bad addresses are undefined behaviour,
/// as the declarations say.
fn raw(p: Prim, a: u64, v: u64) -> RResult<Value> {
    let at = a as usize as *mut u8;
    let null = || Err("runtime error: Raw: address 0".to_string());
    // SAFETY: none in general; `Std.Raw` is the unsafe subset and the
    // program vouches for its addresses (`doc/trust.md`).
    unsafe {
        Ok(match p {
            Prim::RawAlloc => Value::Nat(calloc(a.max(1) as usize, 1) as usize as u64),
            Prim::RawFree => {
                if a != 0 {
                    free(at as *mut std::ffi::c_void);
                }
                Value::Tag(0)
            }
            Prim::RawLoad64 if a != 0 => Value::Nat((at as *const u64).read_unaligned()),
            Prim::RawLoad8 if a != 0 => Value::Nat(*at as u64),
            Prim::RawStore64 if a != 0 => {
                (at as *mut u64).write_unaligned(v);
                Value::Tag(0)
            }
            Prim::RawStore8 if a != 0 => {
                *at = v as u8;
                Value::Tag(0)
            }
            // Aligned: one volatile access (device registers, leeos #9).
            Prim::RawLoad16 if a != 0 => Value::Nat(if a.is_multiple_of(2) {
                (at as *const u16).read_volatile() as u64
            } else {
                (at as *const u16).read_unaligned() as u64
            }),
            Prim::RawLoad32 if a != 0 => Value::Nat(if a.is_multiple_of(4) {
                (at as *const u32).read_volatile() as u64
            } else {
                (at as *const u32).read_unaligned() as u64
            }),
            Prim::RawStore16 if a != 0 => {
                if a.is_multiple_of(2) {
                    (at as *mut u16).write_volatile(v as u16)
                } else {
                    (at as *mut u16).write_unaligned(v as u16)
                }
                Value::Tag(0)
            }
            Prim::RawStore32 if a != 0 => {
                if a.is_multiple_of(4) {
                    (at as *mut u32).write_volatile(v as u32)
                } else {
                    (at as *mut u32).write_unaligned(v as u32)
                }
                Value::Tag(0)
            }
            _ => return null(),
        })
    }
}
