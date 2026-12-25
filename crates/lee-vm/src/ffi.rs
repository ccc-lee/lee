//! Calls to C functions (`@[extern_c "sym"]`) from the VM.
//!
//! At the C level every argument and the result is a `uint64_t`, or a
//! `const char *` for a string; the Lee wrapper the elaborator makes
//! converts `UInt8`…`UInt64`, `Bool` and `Ptr` and masks the result, so a
//! C function on narrower unsigned types is called correctly too. The
//! primitive's name `ffi:CODES:sym` gives the signature: a code per
//! argument (`n` number, `s` string), `>`, the result's code (`n`, `s`, or
//! `u` for none), and `!` when the call is an `IO` action. Symbols are looked up with `dlsym` in the running program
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

impl Sig {
    pub fn parse(codes: &str) -> Option<Sig> {
        let (a, r) = codes.split_once('>')?;
        let (r, io) = match r.strip_suffix('!') {
            Some(r) => (r, true),
            None => (r, false),
        };
        let args = a.as_bytes().to_vec();
        if args.len() > MAX_ARGS || !args.iter().all(|c| matches!(c, b'n' | b's')) {
            return None;
        }
        let ret = match r.as_bytes() {
            [c @ (b'n' | b's' | b'u')] => *c,
            _ => return None,
        };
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

/// A value passed to C: a number, or a string (kept alive for the call).
pub enum Arg {
    Num(u64),
    Str(CString),
}

/// A C function's result, by its signature.
pub enum Ret {
    Num(u64),
    Str(String),
    Unit,
}

/// Calls C function `i`, converting strings to and from `const char *`.
pub fn call_with(i: u32, args: &[Arg]) -> Result<Ret, String> {
    let words: Vec<u64> = args
        .iter()
        .map(|a| match a {
            Arg::Num(n) => *n,
            Arg::Str(c) => c.as_ptr() as u64,
        })
        .collect();
    let r = call(i, &words)?;
    let sig = sig(i);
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
    Ok(())
}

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
pub fn call(i: u32, a: &[u64]) -> Result<u64, String> {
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
