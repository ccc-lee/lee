//! The global allocator: small blocks come from free lists of 16-byte size
//! classes, carved out of 64 KiB chunks from the system allocator; larger
//! or more aligned blocks go to the system allocator. Checking builds and
//! drops millions of small expression nodes, and the system allocator was
//! about 40% of the time of loading the prelude.
//!
//! One pool for the whole process, behind a spin lock: the checker works on
//! one thread at a time, so the lock is almost never contended, and threads
//! that end (the language server checks each edit on a new thread, tactics
//! start solver processes with helper threads) leave nothing behind. Small
//! blocks are plain memory, never returned to the system, but always
//! reusable by their size class.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::UnsafeCell;
use std::ptr::null_mut;
use std::sync::atomic::{AtomicBool, Ordering};

const CLASS: usize = 16;
const NCLASS: usize = 16; // blocks of 16 … 256 bytes
const CHUNK: usize = 64 * 1024;

struct Pool {
    free: [*mut u8; NCLASS],
    bump: *mut u8,
    end: *mut u8,
    chunks: usize,
}

struct Locked {
    busy: AtomicBool,
    pool: UnsafeCell<Pool>,
}

// The pool is only touched while `busy` is held.
unsafe impl Sync for Locked {}

static POOL: Locked = Locked {
    busy: AtomicBool::new(false),
    pool: UnsafeCell::new(Pool {
        free: [null_mut(); NCLASS],
        bump: null_mut(),
        end: null_mut(),
        chunks: 0,
    }),
};

/// Runs `f` on the pool with the lock held. `f` never allocates.
#[inline]
fn with_pool<R>(f: impl FnOnce(&mut Pool) -> R) -> R {
    while POOL
        .busy
        .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
        .is_err()
    {
        std::hint::spin_loop();
    }
    let r = f(unsafe { &mut *POOL.pool.get() });
    POOL.busy.store(false, Ordering::Release);
    r
}

pub struct LeeAlloc;

#[inline]
fn class_of(l: &Layout) -> Option<usize> {
    if l.size() == 0 || l.size() > CLASS * NCLASS || l.align() > CLASS {
        None
    } else {
        Some((l.size() - 1) / CLASS)
    }
}

unsafe impl GlobalAlloc for LeeAlloc {
    #[inline]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let Some(c) = class_of(&l) else {
            return unsafe { System.alloc(l) };
        };
        with_pool(|p| {
            let head = p.free[c];
            if !head.is_null() {
                p.free[c] = unsafe { *(head as *mut *mut u8) };
                return head;
            }
            let size = (c + 1) * CLASS;
            if p.bump.is_null() || (p.end as usize) - (p.bump as usize) < size {
                // The rest of the old chunk goes to the free lists.
                while !p.bump.is_null() && (p.end as usize) - (p.bump as usize) >= CLASS {
                    let left = (p.end as usize) - (p.bump as usize);
                    let k = (left / CLASS).min(NCLASS) - 1;
                    unsafe { *(p.bump as *mut *mut u8) = p.free[k] };
                    p.free[k] = p.bump;
                    p.bump = unsafe { p.bump.add((k + 1) * CLASS) };
                }
                let chunk =
                    unsafe { System.alloc(Layout::from_size_align_unchecked(CHUNK, CLASS)) };
                if chunk.is_null() {
                    return null_mut();
                }
                p.chunks += 1;
                p.bump = chunk;
                p.end = unsafe { chunk.add(CHUNK) };
            }
            let b = p.bump;
            p.bump = unsafe { b.add(size) };
            b
        })
    }

    #[inline]
    unsafe fn dealloc(&self, ptr: *mut u8, l: Layout) {
        let Some(c) = class_of(&l) else {
            return unsafe { System.dealloc(ptr, l) };
        };
        with_pool(|p| {
            unsafe { *(ptr as *mut *mut u8) = p.free[c] };
            p.free[c] = ptr;
        })
    }

    #[inline]
    unsafe fn realloc(&self, ptr: *mut u8, l: Layout, new: usize) -> *mut u8 {
        let nl = unsafe { Layout::from_size_align_unchecked(new, l.align()) };
        match (class_of(&l), class_of(&nl)) {
            (None, None) => unsafe { System.realloc(ptr, l, new) },
            (Some(a), Some(b)) if a == b => ptr,
            _ => {
                let q = unsafe { self.alloc(nl) };
                if !q.is_null() {
                    unsafe {
                        std::ptr::copy_nonoverlapping(ptr, q, l.size().min(new));
                        self.dealloc(ptr, l);
                    }
                }
                q
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn churn() {
        let v: Vec<Box<[u64; 6]>> = (0..200_000).map(|i| Box::new([i; 6])).collect();
        assert_eq!(v[1234][5], 1234);
    }

    fn chunks() -> usize {
        with_pool(|p| p.chunks)
    }

    /// Threads that end leave their memory reusable: one thread after
    /// another filling and freeing the same amount takes no new chunks.
    #[test]
    fn threads_reuse_memory() {
        std::thread::spawn(churn).join().unwrap();
        let after_one = chunks();
        for _ in 0..20 {
            std::thread::spawn(churn).join().unwrap();
        }
        let after_many = chunks();
        // 200 000 blocks of 48 bytes are about 150 chunks; other tests may
        // allocate meanwhile, so allow some slack, not 20 times as many.
        assert!(
            after_many < after_one * 3,
            "{after_one} chunks, then {after_many}"
        );

        // Many short threads that each allocate a little take no chunk
        // each. (One test, so that the two counts do not mix.)
        let before = chunks();
        for _ in 0..2000 {
            std::thread::spawn(|| std::hint::black_box(Box::new([0u64; 4])))
                .join()
                .unwrap();
        }
        assert!(
            chunks() < before + 100,
            "{before} chunks, then {}",
            chunks()
        );
    }
}
