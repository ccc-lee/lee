//! The bytecode and its compiler from the erased IR.
//!
//! A function's frame holds its arguments and locals in numbered slots.
//! Operands live on the same stack above the slots. Closures capture their
//! free variables by value.

use crate::erase::{Ir, Var};
use crate::value::Value;
use lee_core::Name;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prim {
    NatAdd,
    NatSub,
    NatMul,
    NatDiv,
    NatMod,
    NatPow,
    NatBeq,
    NatBle,
    NatSucc,
    NatDecEq,
    NatRepr,
    NatLand,
    NatLor,
    NatXor,
    NatShl,
    NatShr,
    StringHash,
    StrAppend,
    StrLength,
    StrToList,
    StrOfList,
    StrSingleton,
    StrBeq,
    StrPush,
    StrGetOpt,
    StrTake,
    StrDrop,
    StrExtract,
    StrIsPrefixOf,
    ArrayOfList,
    ArrayEmpty,
    ArraySize,
    ArrayGet,
    ArrayGetD,
    ArrayGetOpt,
    ArraySet,
    ArrayPush,
    ArrayPop,
    /// `FloatArray`: in the VM a `Value::Array` of Floats.
    FArrOfArray,
    FArrToArray,
    FArrSize,
    FArrGet,
    FArrSet,
    FArrPush,
    FArrPop,
    Print,
    Println,
    GetLine,
    GetArgs,
    EPrint,
    Exit,
    Errno,
    Errmsg,
    FsRead,
    FsReadBytes,
    RefNew,
    RefGet,
    RefSet,
    NetConnect,
    NetListen,
    NetAccept,
    NetSend,
    NetRecv,
    NetClose,
    NetLocalPort,
    UdpBind,
    UdpSendTo,
    UdpRecvFrom,
    NetPeer,
    NetPoll,
    TlsConnect,
    TlsListen,
    DnsResolve,
    FsWriteBytes,
    FsReadRange,
    FsWrite,
    FsAppend,
    FsRemoveFile,
    FsRemoveDir,
    FsCreateDir,
    FsReadDir,
    FsRename,
    FsKind,
    FloatOfSciPos,
    FloatOfSciNeg,
    FloatUn,
    FloatBin,
    FloatToSci,
    EnvGet,
    CurrentDir,
    MonoNanos,
    UnixNanos,
    Sleep,
    ProcRun,
    ProcStatus,
    ProcStderr,
    ProcSpawn,
    ProcWrite,
    ProcReadLine,
    ProcCloseStdin,
    ProcWait,
    ReadFile,
    WriteFile,
    /// `Std.Raw`: memory at byte addresses, unchecked.
    RawAlloc,
    RawFree,
    RawLoad64,
    RawStore64,
    RawLoad8,
    RawStore8,
    RawLoad16,
    RawStore16,
    RawLoad32,
    RawStore32,
    Panic,
    /// A C function (`@[extern_c]`): its index in `ffi`'s table and arity.
    Ffi(u32),
}

impl Prim {
    /// The primitive behind a constant, with its arity (every argument,
    /// erased ones and the IO world included).
    pub fn lookup(name: &str) -> Option<(Prim, u32)> {
        // `ffi:CODES:sym`: the C function `sym` (see `ffi.rs`).
        if let Some(rest) = name.strip_prefix("ffi:") {
            let (codes, sym) = rest.split_once(':')?;
            let sig = crate::ffi::Sig::parse(codes)?;
            if sym.is_empty() {
                return None;
            }
            let n = sig.arity();
            return Some((Prim::Ffi(crate::ffi::intern(sym, sig)), n));
        }
        Some(match name {
            "Nat.add" => (Prim::NatAdd, 2),
            "Nat.sub" => (Prim::NatSub, 2),
            "Nat.mul" => (Prim::NatMul, 2),
            "Nat.div" => (Prim::NatDiv, 2),
            "Nat.mod" => (Prim::NatMod, 2),
            "Nat.pow" => (Prim::NatPow, 2),
            "Nat.beq" => (Prim::NatBeq, 2),
            "Nat.ble" => (Prim::NatBle, 2),
            "Nat.succ" => (Prim::NatSucc, 1),
            "Nat.decEq" => (Prim::NatDecEq, 2),
            "Nat.repr" => (Prim::NatRepr, 1),
            "Nat.land" => (Prim::NatLand, 2),
            "Nat.lor" => (Prim::NatLor, 2),
            "Nat.xor" => (Prim::NatXor, 2),
            "Nat.shiftLeft" => (Prim::NatShl, 2),
            "Nat.shiftRight" => (Prim::NatShr, 2),
            "String.hash" => (Prim::StringHash, 1),
            "String.append" => (Prim::StrAppend, 2),
            "String.length" => (Prim::StrLength, 1),
            "String.toList" => (Prim::StrToList, 1),
            "String.ofList" => (Prim::StrOfList, 1),
            "String.singleton" => (Prim::StrSingleton, 1),
            "String.beq" => (Prim::StrBeq, 2),
            "String.push" => (Prim::StrPush, 2),
            "String.get?" => (Prim::StrGetOpt, 2),
            "String.take" => (Prim::StrTake, 2),
            "String.drop" => (Prim::StrDrop, 2),
            "String.extract" => (Prim::StrExtract, 3),
            "String.isPrefixOf" => (Prim::StrIsPrefixOf, 2),
            // Arities count the erased type argument and instances.
            "Array.ofList" => (Prim::ArrayOfList, 2),
            "Array.empty" => (Prim::ArrayEmpty, 1),
            "Array.size" => (Prim::ArraySize, 2),
            "Array.get!" => (Prim::ArrayGet, 4),
            "Array.getD" => (Prim::ArrayGetD, 4),
            "Array.get?" => (Prim::ArrayGetOpt, 3),
            "Array.set!" => (Prim::ArraySet, 4),
            "Array.push" => (Prim::ArrayPush, 3),
            "Array.pop" => (Prim::ArrayPop, 2),
            "FloatArray.ofArray" => (Prim::FArrOfArray, 1),
            "FloatArray.toArray" => (Prim::FArrToArray, 1),
            "FloatArray.size" => (Prim::FArrSize, 1),
            "FloatArray.get!" => (Prim::FArrGet, 2),
            "FloatArray.set!" => (Prim::FArrSet, 3),
            "FloatArray.push" => (Prim::FArrPush, 2),
            "FloatArray.pop" => (Prim::FArrPop, 1),
            "IO.print" => (Prim::Print, 2),
            "IO.println" => (Prim::Println, 2),
            "IO.getLine" => (Prim::GetLine, 1),
            "IO.getArgs" => (Prim::GetArgs, 1),
            "IO.readFile" => (Prim::ReadFile, 2),
            "IO.writeFile" => (Prim::WriteFile, 3),
            "IO.eprint" => (Prim::EPrint, 2),
            "IO.exit" => (Prim::Exit, 2),
            "IO.errno" => (Prim::Errno, 1),
            "IO.errmsg" => (Prim::Errmsg, 1),
            "IO.fsRead" => (Prim::FsRead, 2),
            "IO.fsReadBytes" => (Prim::FsReadBytes, 2),
            "IO.refNew" => (Prim::RefNew, 3),
            "IO.refGet" => (Prim::RefGet, 3),
            "IO.refSet" => (Prim::RefSet, 4),
            "IO.netConnect" => (Prim::NetConnect, 3),
            "IO.netListen" => (Prim::NetListen, 3),
            "IO.netAccept" => (Prim::NetAccept, 2),
            "IO.netSend" => (Prim::NetSend, 3),
            "IO.netRecv" => (Prim::NetRecv, 3),
            "IO.netClose" => (Prim::NetClose, 2),
            "IO.netLocalPort" => (Prim::NetLocalPort, 2),
            "IO.udpBind" => (Prim::UdpBind, 3),
            "IO.udpSendTo" => (Prim::UdpSendTo, 5),
            "IO.udpRecvFrom" => (Prim::UdpRecvFrom, 3),
            "IO.netPeer" => (Prim::NetPeer, 1),
            "IO.netPoll" => (Prim::NetPoll, 3),
            "IO.tlsConnect" => (Prim::TlsConnect, 4),
            "IO.tlsListen" => (Prim::TlsListen, 5),
            "IO.dnsResolve" => (Prim::DnsResolve, 2),
            "IO.fsWriteBytes" => (Prim::FsWriteBytes, 3),
            "IO.fsReadRange" => (Prim::FsReadRange, 4),
            "IO.fsWrite" => (Prim::FsWrite, 3),
            "IO.fsAppend" => (Prim::FsAppend, 3),
            "IO.fsRemoveFile" => (Prim::FsRemoveFile, 2),
            "IO.fsRemoveDir" => (Prim::FsRemoveDir, 2),
            "IO.fsCreateDir" => (Prim::FsCreateDir, 2),
            "IO.fsReadDir" => (Prim::FsReadDir, 2),
            "IO.fsRename" => (Prim::FsRename, 3),
            "IO.fsKind" => (Prim::FsKind, 2),
            "Float.ofSciPos" => (Prim::FloatOfSciPos, 2),
            "Float.ofSciNeg" => (Prim::FloatOfSciNeg, 2),
            "Float.un" => (Prim::FloatUn, 2),
            "Float.bin" => (Prim::FloatBin, 3),
            "Float.toSci" => (Prim::FloatToSci, 1),
            "IO.envGet" => (Prim::EnvGet, 2),
            "IO.currentDir" => (Prim::CurrentDir, 1),
            "IO.monoNanos" => (Prim::MonoNanos, 1),
            "IO.unixNanos" => (Prim::UnixNanos, 1),
            "IO.sleep" => (Prim::Sleep, 2),
            "IO.procRun" => (Prim::ProcRun, 8),
            "IO.procStatus" => (Prim::ProcStatus, 1),
            "IO.procStderr" => (Prim::ProcStderr, 1),
            "IO.procSpawn" => (Prim::ProcSpawn, 5),
            "IO.procWrite" => (Prim::ProcWrite, 3),
            "IO.procReadLine" => (Prim::ProcReadLine, 2),
            "IO.procCloseStdin" => (Prim::ProcCloseStdin, 2),
            "IO.procWait" => (Prim::ProcWait, 2),
            "Raw.alloc" => (Prim::RawAlloc, 2),
            "Raw.free" => (Prim::RawFree, 2),
            "Raw.load64" => (Prim::RawLoad64, 2),
            "Raw.store64" => (Prim::RawStore64, 3),
            "Raw.load8" => (Prim::RawLoad8, 2),
            "Raw.store8" => (Prim::RawStore8, 3),
            "Raw.load16" => (Prim::RawLoad16, 2),
            "Raw.store16" => (Prim::RawStore16, 3),
            "Raw.load32" => (Prim::RawLoad32, 2),
            "Raw.store32" => (Prim::RawStore32, 3),
            "panic" => (Prim::Panic, 3),
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Op {
    Local(u32),
    /// A local's last use on this path: moves it out of its slot, so that
    /// a value referenced once stays unshared (and can be updated in place).
    Move(u32),
    Free(u32),
    Global(u32),
    Const(u32),
    Erased,
    /// Pops the free variables, pushes a closure.
    Closure {
        code: u32,
        nfree: u32,
    },
    Ctor {
        tag: u32,
        n: u32,
    },
    Call(u32),
    TailCall(u32),
    /// A call of global `g` with `n` arguments on the stack (the function
    /// is not pushed): when the global is a closure of arity `n`, it is
    /// entered (or its primitive run) without touching its value.
    CallG {
        g: u32,
        n: u32,
    },
    TailCallG {
        g: u32,
        n: u32,
    },
    Ret,
    Store(u32),
    /// Pops the scrutinee and jumps by its constructor.
    Case(u32),
    Jump(u32),
    Panic(u32),
    Prim(Prim),
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub pc: u32,
    pub base: u32,
    pub nfields: u32,
}

#[derive(Debug)]
pub struct Code {
    pub name: String,
    pub arity: u32,
    pub nslots: u32,
    pub ops: Vec<Op>,
    pub tables: Vec<Vec<Arm>>,
}

/// What the compiler needs from the program: global and constant indices.
pub trait Linker {
    fn global(&mut self, n: &Name) -> u32;
    fn constant(&mut self, v: Value) -> u32;
    fn add_code(&mut self, c: Code) -> u32;
}

struct Fn<'l> {
    linker: &'l mut dyn Linker,
    name: String,
    slots: HashMap<Var, u32>,
    frees: HashMap<Var, u32>,
    nslots: u32,
    ops: Vec<Op>,
    tables: Vec<Vec<Arm>>,
    /// Variables used after the expression being compiled.
    live: Vec<Var>,
}

/// Compiles `fun params => body` (no free variables beyond `frees`).
pub fn compile_fn(
    linker: &mut dyn Linker,
    name: &str,
    params: &[Var],
    frees: &[Var],
    body: &Ir,
) -> Result<u32, String> {
    let mut f = Fn {
        linker,
        name: name.to_string(),
        slots: HashMap::new(),
        frees: frees
            .iter()
            .enumerate()
            .map(|(i, v)| (*v, i as u32))
            .collect(),
        nslots: 0,
        ops: Vec::new(),
        tables: Vec::new(),
        live: Vec::new(),
    };
    for p in params {
        let s = f.new_slot();
        f.slots.insert(*p, s);
    }
    f.expr(body, true)?;
    let code = Code {
        name: f.name,
        arity: params.len() as u32,
        nslots: f.nslots.max(params.len() as u32),
        ops: f.ops,
        tables: f.tables,
    };
    Ok(f.linker.add_code(code))
}

/// The free variables of `e`, in first-occurrence order.
pub fn free_vars(e: &Ir) -> Vec<Var> {
    fn go(e: &Ir, bound: &mut Vec<Var>, out: &mut Vec<Var>) {
        match e {
            Ir::Var(v) => {
                if !bound.contains(v) && !out.contains(v) {
                    out.push(*v);
                }
            }
            Ir::Global(_) | Ir::Lit(_) | Ir::Str(_) | Ir::Erased | Ir::Panic(_) => {}
            Ir::Lam(ps, b) => {
                let n = bound.len();
                bound.extend(ps.iter().copied());
                go(b, bound, out);
                bound.truncate(n);
            }
            Ir::App(f, a) => {
                go(f, bound, out);
                for x in a {
                    go(x, bound, out);
                }
            }
            Ir::Let(v, x, b) => {
                go(x, bound, out);
                bound.push(*v);
                go(b, bound, out);
                bound.pop();
            }
            Ir::Ctor(_, a) => {
                for x in a {
                    go(x, bound, out);
                }
            }
            Ir::Case(s, arms) => {
                go(s, bound, out);
                for (fs, b) in arms {
                    let n = bound.len();
                    bound.extend(fs.iter().copied());
                    go(b, bound, out);
                    bound.truncate(n);
                }
            }
        }
    }
    let mut out = Vec::new();
    go(e, &mut Vec::new(), &mut out);
    out
}

impl Fn<'_> {
    fn new_slot(&mut self) -> u32 {
        self.nslots += 1;
        self.nslots - 1
    }

    fn ret(&mut self, tail: bool) {
        if tail {
            self.ops.push(Op::Ret);
        }
    }

    fn var(&mut self, v: Var) -> Result<(), String> {
        if let Some(s) = self.slots.get(&v) {
            self.ops.push(if self.live.contains(&v) {
                Op::Local(*s)
            } else {
                Op::Move(*s)
            });
        } else if let Some(i) = self.frees.get(&v) {
            self.ops.push(Op::Free(*i));
        } else {
            return Err(format!("{}: unbound variable #{v}", self.name));
        }
        Ok(())
    }

    /// Compiles `e` with the variables of `later` live after it too.
    fn expr_then(&mut self, e: &Ir, later: &[&Ir]) -> Result<(), String> {
        let saved = self.live.clone();
        for l in later {
            for v in free_vars(l) {
                if !self.live.contains(&v) {
                    self.live.push(v);
                }
            }
        }
        let r = self.expr(e, false);
        self.live = saved;
        r
    }

    /// Pushes the values of `es` in order.
    fn exprs(&mut self, es: &[&Ir]) -> Result<(), String> {
        for i in 0..es.len() {
            self.expr_then(es[i], &es[i + 1..])?;
        }
        Ok(())
    }

    fn expr(&mut self, e: &Ir, tail: bool) -> Result<(), String> {
        match e {
            Ir::Var(v) => {
                self.var(*v)?;
                self.ret(tail);
            }
            Ir::Global(n) => {
                let g = self.linker.global(n);
                self.ops.push(Op::Global(g));
                self.ret(tail);
            }
            Ir::Str(st) => {
                let k = self.linker.constant(Value::string(st));
                self.ops.push(Op::Const(k));
                self.ret(tail);
            }
            Ir::Lit(n) => {
                let k = self.linker.constant(Value::nat(n.clone()));
                self.ops.push(Op::Const(k));
                self.ret(tail);
            }
            Ir::Erased => {
                self.ops.push(Op::Erased);
                self.ret(tail);
            }
            Ir::Panic(msg) => {
                let k = self.linker.constant(Value::string(msg));
                self.ops.push(Op::Panic(k));
            }
            Ir::Lam(ps, b) => {
                let fv = free_vars(e);
                let saved = self.live.clone();
                for (i, v) in fv.iter().enumerate() {
                    // Captured twice in one closure: copy the first time.
                    self.live = saved.clone();
                    self.live.extend(fv[i + 1..].iter().copied());
                    self.var(*v)?;
                }
                self.live = saved;
                let name = format!("{}.λ", self.name);
                let code = compile_fn(self.linker, &name, ps, &fv, b)?;
                self.ops.push(Op::Closure {
                    code,
                    nfree: fv.len() as u32,
                });
                self.ret(tail);
            }
            Ir::App(f, args) if matches!(&**f, Ir::Global(_)) => {
                let Ir::Global(name) = &**f else {
                    unreachable!()
                };
                let es: Vec<&Ir> = args.iter().collect();
                self.exprs(&es)?;
                let g = self.linker.global(name);
                let n = args.len() as u32;
                self.ops.push(if tail {
                    Op::TailCallG { g, n }
                } else {
                    Op::CallG { g, n }
                });
            }
            Ir::App(f, args) => {
                let mut es: Vec<&Ir> = vec![f];
                es.extend(args.iter());
                self.exprs(&es)?;
                let n = args.len() as u32;
                self.ops
                    .push(if tail { Op::TailCall(n) } else { Op::Call(n) });
            }
            Ir::Let(v, x, b) => {
                self.expr_then(x, &[b])?;
                let s = self.new_slot();
                self.ops.push(Op::Store(s));
                self.slots.insert(*v, s);
                self.expr(b, tail)?;
            }
            Ir::Ctor(tag, fields) => {
                let es: Vec<&Ir> = fields.iter().collect();
                self.exprs(&es)?;
                self.ops.push(Op::Ctor {
                    tag: *tag,
                    n: fields.len() as u32,
                });
                self.ret(tail);
            }
            Ir::Case(s, arms) => {
                let bodies: Vec<&Ir> = arms.iter().map(|(_, b)| b).collect();
                self.expr_then(s, &bodies)?;
                let t = self.tables.len() as u32;
                self.tables.push(Vec::new());
                self.ops.push(Op::Case(t));
                let mut jumps = Vec::new();
                let mut table = Vec::new();
                for (fields, body) in arms {
                    let base = self.nslots;
                    for f in fields {
                        let s = self.new_slot();
                        self.slots.insert(*f, s);
                    }
                    table.push(Arm {
                        pc: self.ops.len() as u32,
                        base,
                        nfields: fields.len() as u32,
                    });
                    self.expr(body, tail)?;
                    if !tail {
                        jumps.push(self.ops.len());
                        self.ops.push(Op::Jump(0));
                    }
                }
                let end = self.ops.len() as u32;
                for j in jumps {
                    self.ops[j] = Op::Jump(end);
                }
                self.tables[t as usize] = table;
            }
        }
        Ok(())
    }
}
