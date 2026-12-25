//! The process main thread for `lee run`'s `lee_platform_main` hook.
//!
//! `lee` works on a large-stack thread; the main thread waits for work in
//! `serve` (tasks it is sent) until that thread ends. When a `--ffi`
//! library defines `lee_platform_main`, `run_with_hook` sends the main
//! thread a task that calls it, and runs the Lee program when the hook
//! calls `run_lee` (from any thread), as a natively built program does
//! (`runtime/lee.c`).

use std::sync::mpsc::{channel, Receiver, RecvTimeoutError, Sender};
use std::sync::{Condvar, Mutex, OnceLock};

type Task = Box<dyn FnOnce() + Send>;

static TASKS: OnceLock<Mutex<Sender<Task>>> = OnceLock::new();

/// The hook's progress: the program may run (`Go`), has ended (`Done`).
#[derive(Clone, Copy, PartialEq)]
enum State {
    Waiting,
    Go,
    Done,
}

static STATE: Mutex<State> = Mutex::new(State::Waiting);
static CHANGED: Condvar = Condvar::new();

fn set(s: State) {
    *STATE.lock().unwrap() = s;
    CHANGED.notify_all();
}

fn wait_for(s: State) {
    let mut g = STATE.lock().unwrap();
    while *g != s {
        g = CHANGED.wait(g).unwrap();
    }
}

/// The receiving end, made before the work thread starts.
pub fn init() -> Receiver<Task> {
    let (tx, rx) = channel();
    let _ = TASKS.set(Mutex::new(tx));
    rx
}

/// Runs on the main thread: the tasks sent, until `worker` has ended.
pub fn serve<T>(rx: Receiver<Task>, worker: std::thread::JoinHandle<T>) -> std::thread::Result<T> {
    loop {
        match rx.recv_timeout(std::time::Duration::from_millis(20)) {
            Ok(task) => task(),
            Err(RecvTimeoutError::Timeout) => {
                if worker.is_finished() {
                    break;
                }
            }
            Err(RecvTimeoutError::Disconnected) => break,
        }
    }
    worker.join()
}

/// `run_lee` for the hook: lets the program run and returns when it ends.
extern "C" fn run_lee() {
    set(State::Go);
    wait_for(State::Done);
}

type Hook = extern "C" fn(
    std::os::raw::c_int,
    *mut *mut std::os::raw::c_char,
    extern "C" fn(),
) -> std::os::raw::c_int;

/// Hands the main thread to the hook at address `hook` (with `argv`), then
/// waits until the hook calls `run_lee`; `program` runs here, on this
/// thread, and returns its exit status (`None`: success). When the hook
/// returns, the process exits with its result.
pub fn run_with_hook(hook: usize, argv: Vec<String>, program: impl FnOnce() -> Option<u8>) {
    let task: Task = Box::new(move || {
        let args: Vec<std::ffi::CString> = argv
            .into_iter()
            .map(|a| std::ffi::CString::new(a).unwrap_or_default())
            .collect();
        let mut ptrs: Vec<*mut std::os::raw::c_char> =
            args.iter().map(|a| a.as_ptr() as *mut _).collect();
        ptrs.push(std::ptr::null_mut());
        // SAFETY: `hook` is the address of `lee_platform_main`, whose
        // signature the library promises (see `lee_vm::ffi::platform_main`).
        let f: Hook = unsafe { std::mem::transmute::<usize, Hook>(hook) };
        let r = f((ptrs.len() - 1) as _, ptrs.as_mut_ptr(), run_lee);
        let _ = std::io::Write::flush(&mut std::io::stdout());
        std::process::exit(r);
    });
    let sent = TASKS
        .get()
        .map(|t| t.lock().unwrap().send(task).is_ok())
        .unwrap_or(false);
    if !sent {
        eprintln!("lee run: no main thread to give `lee_platform_main`");
        std::process::exit(2);
    }
    wait_for(State::Go);
    let code = program();
    if let Some(c) = code {
        // `IO.exit` or an error: the process ends now, as natively.
        std::process::exit(c as i32);
    }
    set(State::Done);
    // The hook decides when the process ends (its result is the status).
    loop {
        std::thread::park();
    }
}
