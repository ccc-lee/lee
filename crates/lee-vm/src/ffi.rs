//! Calls to C functions (`@[extern_c "sym"]`) from the VM.
//!
//! At the C level every argument and the result is a `uint64_t`, or a
//! `const char *` for a string; the Lee wrapper the elaborator makes
//! converts `UInt8`…`UInt64`, `Bool` and `Ptr` and masks the result, so a
//! C function on narrower unsigned types is called correctly too. The
//! primitive's name `ffi:CODES:sym` gives the signature: a code per
//! argument (`n` number, `s` string, `b` byte array: a pointer and a
//! length, `p` a structure's bytes: a pointer, `f` a Lee function: a handle), `>`, the result's code (`n`, `s`, `b`: a `malloc`ed buffer whose
//! length the function writes through a last `uint64_t *` argument, or `u`
//! for none), and `!` when the call is an `IO` action. Symbols are looked up with `dlsym` in the running program
//! and in the shared libraries given to `lee run --ffi LIB` (or listed in
//! `LEE_FFI_LIBS`, separated by `:`).

use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::sync::Mutex;

#[cfg_attr(target_os = "linux", link(name = "dl"))]
extern "C" {
    fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
    fn fflush(stream: *mut c_void) -> c_int;
}

const RTLD_NOW: c_int = 2;
#[cfg(target_os = "macos")]
const RTLD_GLOBAL: c_int = 8;
#[cfg(not(target_os = "macos"))]
const RTLD_GLOBAL: c_int = 0x100;

/// Most arguments a C function may take.
pub const MAX_ARGS: usize = 8;

/// A C function's signature, from the codes in `ffi:CODES:sym`.
#[derive(Clone, Debug, PartialEq)]
pub struct Sig {
    pub args: Vec<u8>,
    pub ret: u8,
    pub io: bool,
}

/// A pointer and a length as an argument (a third word as a result).
fn has_len(c: u8) -> bool {
    matches!(c, b'b' | b'd' | b'q')
}

impl Sig {
    pub fn parse(codes: &str) -> Option<Sig> {
        let (a, r) = codes.split_once('>')?;
        let (r, io) = match r.strip_suffix('!') {
            Some(r) => (r, true),
            None => (r, false),
        };
        let args = a.as_bytes().to_vec();
        if !args.iter().all(|c| {
            matches!(
                c,
                b'n' | b'1'
                    | b'2'
                    | b'4'
                    | b'o'
                    | b'r'
                    | b's'
                    | b'b'
                    | b'd'
                    | b'q'
                    | b'g'
                    | b'f'
                    | b'p'
            )
        }) {
            return None;
        }
        let ret = match r.as_bytes() {
            [c @ (b'n' | b'1' | b'2' | b'4' | b'o' | b'r' | b's' | b'u' | b'b' | b'd' | b'q'
            | b'g')] => *c,
            _ => return None,
        };
        // A byte array takes two words, and as a result a third (`len *`).
        let words =
            args.iter().map(|&c| 1 + has_len(c) as usize).sum::<usize>() + has_len(ret) as usize;
        if words > MAX_ARGS {
            return None;
        }
        Some(Sig { args, ret, io })
    }

    /// The primitive's arity: the arguments and, for `IO`, the world.
    pub fn arity(&self) -> u32 {
        self.args.len() as u32 + self.io as u32
    }
}

struct Table {
    syms: Vec<String>,
    sigs: Vec<Sig>,
    ptrs: Vec<Option<usize>>,
    libs_loaded: bool,
    libs: Vec<String>,
}

static TABLE: Mutex<Table> = Mutex::new(Table {
    syms: Vec::new(),
    sigs: Vec::new(),
    ptrs: Vec::new(),
    libs_loaded: false,
    libs: Vec::new(),
});

/// The index of a C function, for `Prim::Ffi`.
pub fn intern(sym: &str, sig: Sig) -> u32 {
    let mut t = TABLE.lock().unwrap();
    if let Some(i) = (0..t.syms.len()).find(|&i| t.syms[i] == sym && t.sigs[i] == sig) {
        return i as u32;
    }
    t.syms.push(sym.to_string());
    t.sigs.push(sig);
    t.ptrs.push(None);
    (t.syms.len() - 1) as u32
}

pub fn symbol(i: u32) -> String {
    TABLE.lock().unwrap().syms[i as usize].clone()
}

pub fn sig(i: u32) -> Sig {
    TABLE.lock().unwrap().sigs[i as usize].clone()
}

/// A value passed to C: a number, a string or bytes (kept alive for the
/// call).
pub enum Arg {
    Num(u64),
    Str(CString),
    /// `const uint8_t *`, then the length.
    Bytes(Vec<u8>),
    /// `const void *` to these bytes (a structure), no length.
    Ptr(Vec<u8>),
    /// `const double *`, then the length.
    Floats(Vec<f64>),
    /// `const uint64_t *`, then the length.
    Words(Vec<u64>),
    /// A `double`.
    Float(f64),
}

/// A C function's result, by its signature.
pub enum Ret {
    Num(u64),
    Str(String),
    Unit,
    Bytes(Vec<u8>),
    Floats(Vec<f64>),
    Words(Vec<u64>),
}

extern "C" {
    fn free(p: *mut c_void);
}

/// Calls C function `i`, converting strings to and from `const char *`.
pub fn call_with(i: u32, args: &[Arg]) -> Result<Ret, String> {
    let sig = sig(i);
    let mut words: Vec<u64> = Vec::new();
    let mut floats: Vec<f64> = Vec::new();
    for a in args {
        match a {
            Arg::Num(n) => words.push(*n),
            Arg::Str(c) => words.push(c.as_ptr() as u64),
            Arg::Bytes(b) => {
                words.push(b.as_ptr() as u64);
                words.push(b.len() as u64);
            }
            Arg::Ptr(b) => words.push(b.as_ptr() as u64),
            Arg::Floats(f) => {
                words.push(f.as_ptr() as u64);
                words.push(f.len() as u64);
            }
            Arg::Words(w) => {
                words.push(w.as_ptr() as u64);
                words.push(w.len() as u64);
            }
            Arg::Float(f) => floats.push(*f),
        }
    }
    // A byte-array result: its length comes back through this word.
    let mut out_len: u64 = 0;
    if has_len(sig.ret) {
        words.push(&mut out_len as *mut u64 as u64);
    }
    let r = call(i, &words, &floats, sig.ret == b'g')?;
    if sig.io {
        // What the C function printed goes out before what Lee prints next.
        // SAFETY: fflush(NULL) flushes every C output stream.
        unsafe { fflush(std::ptr::null_mut()) };
    }
    Ok(match sig.ret {
        b's' => {
            if r == 0 {
                Ret::Str(String::new())
            } else {
                // SAFETY: the declaration states that the function returns
                // a NUL-terminated string (or NULL); it is copied at once.
                Ret::Str(
                    unsafe { CStr::from_ptr(r as usize as *const c_char) }
                        .to_string_lossy()
                        .into_owned(),
                )
            }
        }
        b'u' => Ret::Unit,
        b'b' => {
            if r == 0 {
                Ret::Bytes(Vec::new())
            } else {
                let p = r as usize as *mut u8;
                // SAFETY: the declaration states that the function returns a
                // `malloc`ed buffer of `out_len` bytes (or NULL); it is
                // copied, then freed, as the convention says.
                let v = unsafe { std::slice::from_raw_parts(p, out_len as usize) }.to_vec();
                unsafe { free(p as *mut c_void) };
                Ret::Bytes(v)
            }
        }
        b'd' => {
            if r == 0 {
                Ret::Floats(Vec::new())
            } else {
                let p = r as usize as *mut f64;
                // SAFETY: the declaration states that the function returns a
                // `malloc`ed buffer of `out_len` doubles (or NULL); it is
                // copied, then freed, as the convention says.
                let v = unsafe { std::slice::from_raw_parts(p, out_len as usize) }.to_vec();
                unsafe { free(p as *mut c_void) };
                Ret::Floats(v)
            }
        }
        b'q' => {
            if r == 0 {
                Ret::Words(Vec::new())
            } else {
                let p = r as usize as *mut u64;
                // SAFETY: as for `b'd'`, with `out_len` 64-bit words.
                let v = unsafe { std::slice::from_raw_parts(p, out_len as usize) }.to_vec();
                unsafe { free(p as *mut c_void) };
                Ret::Words(v)
            }
        }
        // A Float is its bits; every NaN is the one NaN Lee's operations make.
        b'g' => Ret::Num(if f64::from_bits(r).is_nan() {
            0x7ff8_0000_0000_0000
        } else {
            r
        }),
        // A narrower C result leaves the register's upper bits unspecified.
        b'1' => Ret::Num(r & 0xff),
        b'2' => Ret::Num(r & 0xffff),
        b'4' => Ret::Num(r & 0xffff_ffff),
        b'o' => Ret::Num((r & 0xff != 0) as u64),
        _ => Ret::Num(r),
    })
}

/// Shared libraries to search, in addition to `LEE_FFI_LIBS`.
pub fn add_libs(paths: &[String]) {
    let mut t = TABLE.lock().unwrap();
    t.libs.extend(paths.iter().cloned());
    t.libs_loaded = false;
}

fn load_libs(t: &mut Table) -> Result<(), String> {
    if t.libs_loaded {
        return Ok(());
    }
    let mut libs = t.libs.clone();
    if let Ok(v) = std::env::var("LEE_FFI_LIBS") {
        libs.extend(v.split(':').filter(|s| !s.is_empty()).map(String::from));
    }
    for l in libs {
        let c = CString::new(l.clone()).map_err(|_| format!("ffi: bad library path `{l}`"))?;
        // SAFETY: `c` is a valid C string; loading runs the library's
        // initializers, which is what asking for the library means.
        let h = unsafe { dlopen(c.as_ptr(), RTLD_NOW | RTLD_GLOBAL) };
        if h.is_null() {
            // SAFETY: dlerror returns a C string or null.
            let why = unsafe {
                let e = dlerror();
                if e.is_null() {
                    String::new()
                } else {
                    CStr::from_ptr(e).to_string_lossy().into_owned()
                }
            };
            return Err(format!("ffi: cannot load `{l}`: {why}"));
        }
    }
    t.libs_loaded = true;
    register_callback();
    Ok(())
}

/// The VM's handler for `lee_callback` during a C call that received Lee
/// functions: the handle (1 + its index among them) and the arguments.
pub type Handler = Box<dyn FnMut(u64, &[u64]) -> u64>;

thread_local! {
    /// Set by the VM around a C call that receives Lee functions.
    pub static HANDLER: std::cell::RefCell<Option<Handler>> = const { std::cell::RefCell::new(None) };
}

/// What `lee_callback` (in the shim library `lee run` builds with `--ffi`
/// C files) calls: the current handler, taken out while it runs so that a
/// nested C call can install its own.
extern "C" fn vm_callback_entry(f: u64, n: u32, args: *const u64) -> u64 {
    let xs: Vec<u64> = if n == 0 || args.is_null() {
        Vec::new()
    } else {
        // SAFETY: the shim passes `n` (at most 8) arguments it copied.
        unsafe { std::slice::from_raw_parts(args, n.min(MAX_ARGS as u32) as usize) }.to_vec()
    };
    let Some(mut h) = HANDLER.with(|c| c.borrow_mut().take()) else {
        return 0;
    };
    let r = h(f, &xs);
    HANDLER.with(|c| *c.borrow_mut() = Some(h));
    r
}

/// Gives the shim library, if loaded, the VM's entry for `lee_callback`.
fn register_callback() {
    let c = CString::new("lee_vm_set_callback").unwrap();
    // SAFETY: as in `resolve`.
    let p = unsafe { dlsym(dlopen(std::ptr::null(), RTLD_NOW), c.as_ptr()) };
    if p.is_null() {
        return;
    }
    type Entry = extern "C" fn(u64, u32, *const u64) -> u64;
    // SAFETY: the shim defines `void lee_vm_set_callback(entry)`.
    let set: extern "C" fn(Entry) = unsafe { std::mem::transmute(p) };
    set(vm_callback_entry);
}

/// The C source of the shim library: `lee_callback` forwards to the VM.
pub const CALLBACK_SHIM: &str = "#include <stdint.h>\n#include <stdarg.h>\n\
static uint64_t (*lee_vm_handler)(uint64_t, uint32_t, const uint64_t *);\n\
void lee_vm_set_callback(uint64_t (*h)(uint64_t, uint32_t, const uint64_t *)) { lee_vm_handler = h; }\n\
uint64_t lee_callback(uint64_t f, uint32_t n, ...) {\n\
    uint64_t a[8]; va_list ap; va_start(ap, n);\n\
    for (uint32_t i = 0; i < n && i < 8; i++) a[i] = va_arg(ap, uint64_t);\n\
    va_end(ap);\n\
    return lee_vm_handler ? lee_vm_handler(f, n < 8 ? n : 8, a) : 0;\n\
}\n";

/// The `lee_platform_main` hook of the `--ffi` libraries, if one defines
/// it: `int lee_platform_main(int argc, char **argv, void (*run_lee)(void))`
/// takes the process main thread and runs the program through `run_lee`.
/// Loads the libraries.
pub fn platform_main() -> Result<Option<usize>, String> {
    let mut t = TABLE.lock().unwrap();
    if t.libs.is_empty() && std::env::var_os("LEE_FFI_LIBS").is_none() {
        return Ok(None);
    }
    load_libs(&mut t)?;
    let c = CString::new("lee_platform_main").unwrap();
    // SAFETY: as in `resolve`.
    let p = unsafe { dlsym(dlopen(std::ptr::null(), RTLD_NOW), c.as_ptr()) };
    Ok(if p.is_null() { None } else { Some(p as usize) })
}

fn resolve(i: u32) -> Result<usize, String> {
    let mut t = TABLE.lock().unwrap();
    if let Some(p) = t.ptrs[i as usize] {
        return Ok(p);
    }
    load_libs(&mut t)?;
    let sym = t.syms[i as usize].clone();
    let c = CString::new(sym.clone()).map_err(|_| format!("ffi: bad symbol `{sym}`"))?;
    // SAFETY: dlopen(NULL) gives the program's global symbol scope, which
    // includes the libraries loaded with RTLD_GLOBAL.
    let p = unsafe { dlsym(dlopen(std::ptr::null(), RTLD_NOW), c.as_ptr()) };
    if p.is_null() {
        return Err(format!(
            "ffi: no C function `{sym}` (give its library with `lee run --ffi LIB`)"
        ));
    }
    t.ptrs[i as usize] = Some(p as usize);
    Ok(p as usize)
}

/// Calls C function `i` with `uint64_t` arguments.
/// Integer and floating-point arguments travel in separate registers
/// (arm64 and x86-64 System V number each kind on its own), so one call
/// with 8 of each serves every mix: the callee reads the ones it takes. A
/// `double` result (`float_ret`) comes back as its bits.
pub fn call(i: u32, a: &[u64], f: &[f64], float_ret: bool) -> Result<u64, String> {
    if !f.is_empty() || float_ret {
        let p = resolve(i)?;
        if a.len() > MAX_ARGS || f.len() > MAX_ARGS {
            return Err(format!("ffi: at most {MAX_ARGS} arguments of each kind"));
        }
        let mut x = [0u64; 8];
        x[..a.len()].copy_from_slice(a);
        let mut d = [0f64; 8];
        d[..f.len()].copy_from_slice(f);
        type FI = extern "C" fn(
            u64,
            u64,
            u64,
            u64,
            u64,
            u64,
            u64,
            u64,
            f64,
            f64,
            f64,
            f64,
            f64,
            f64,
            f64,
            f64,
        ) -> u64;
        type FD = extern "C" fn(
            u64,
            u64,
            u64,
            u64,
            u64,
            u64,
            u64,
            u64,
            f64,
            f64,
            f64,
            f64,
            f64,
            f64,
            f64,
            f64,
        ) -> f64;
        // SAFETY: as below; the declaration states the C types, and the
        // registers the function does not take are ignored by it.
        unsafe {
            return Ok(if float_ret {
                std::mem::transmute::<usize, FD>(p)(
                    x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], d[0], d[1], d[2], d[3], d[4],
                    d[5], d[6], d[7],
                )
                .to_bits()
            } else {
                std::mem::transmute::<usize, FI>(p)(
                    x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], d[0], d[1], d[2], d[3], d[4],
                    d[5], d[6], d[7],
                )
            });
        }
    }
    let p = resolve(i)?;
    type F0 = extern "C" fn() -> u64;
    // SAFETY: the declaration `@[extern_c]` states that the symbol is a C
    // function taking these unsigned integers and returning one; this is
    // the trust the FFI asks for (doc/trust.md). Each argument and the
    // result travel in a 64-bit register, so narrower unsigned C types are
    // read correctly, and the Lee wrapper masks the result.
    unsafe {
        let r = match a.len() {
            0 => std::mem::transmute::<usize, F0>(p)(),
            1 => std::mem::transmute::<usize, extern "C" fn(u64) -> u64>(p)(a[0]),
            2 => std::mem::transmute::<usize, extern "C" fn(u64, u64) -> u64>(p)(a[0], a[1]),
            3 => std::mem::transmute::<usize, extern "C" fn(u64, u64, u64) -> u64>(p)(
                a[0], a[1], a[2],
            ),
            4 => std::mem::transmute::<usize, extern "C" fn(u64, u64, u64, u64) -> u64>(p)(
                a[0], a[1], a[2], a[3],
            ),
            5 => std::mem::transmute::<usize, extern "C" fn(u64, u64, u64, u64, u64) -> u64>(p)(
                a[0], a[1], a[2], a[3], a[4],
            ),
            6 => std::mem::transmute::<usize, extern "C" fn(u64, u64, u64, u64, u64, u64) -> u64>(
                p,
            )(a[0], a[1], a[2], a[3], a[4], a[5]),
            7 => std::mem::transmute::<
                usize,
                extern "C" fn(u64, u64, u64, u64, u64, u64, u64) -> u64,
            >(p)(a[0], a[1], a[2], a[3], a[4], a[5], a[6]),
            8 => std::mem::transmute::<
                usize,
                extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64) -> u64,
            >(p)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]),
            n => return Err(format!("ffi: {n} arguments; at most {MAX_ARGS}")),
        };
        Ok(r)
    }
}
