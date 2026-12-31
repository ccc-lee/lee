/* The machine for the freestanding C library (libc.c), QEMU `virt` in
   machine mode: output to the 16550 UART, a heap between the program and
   the stack, exit through the test device (pass 0x5555, fail
   0x3333 | code << 16). */
#include <errno.h>
#include <stdint.h>

#define UART ((volatile uint8_t *)0x10000000)
#define UART_LSR ((volatile uint8_t *)0x10000005)
#define TEST ((volatile uint32_t *)0x100000)

extern char __heap_start[], __heap_end[];
static char *brk = __heap_start;

static void putc_uart(char c) {
    while (!(*UART_LSR & 0x20)) {
    }
    *UART = (uint8_t)c;
}

/* Output: every descriptor goes to the UART. Weak, so an operating
   system's user runtime gives its own (files from fopen write through it). */
__attribute__((weak)) int _write(int fd, const char *buf, int n) {
    (void)fd;
    for (int i = 0; i < n; i++) {
        if (buf[i] == '\n') putc_uart('\r');
        putc_uart(buf[i]);
    }
    return n;
}

void *_sbrk(intptr_t inc) {
    if (brk + inc > __heap_end) {
        errno = ENOMEM;
        return (void *)-1;
    }
    char *old = brk;
    brk += inc;
    return old;
}

/* Input for stdin (getchar, fgetc, fread): none by default, end of input
   at once. Weak, so an operating system's user runtime gives its own
   (leeos reads through its read system call). */
__attribute__((weak)) int _read(int fd, char *buf, int n) {
    (void)fd, (void)buf, (void)n;
    return 0;
}

/* Files (fopen, fread, fwrite, fseek, fclose in libc.c; Lee's IO.FS with
   -DLEE_STDIO_FILES): none by default, so fopen fails with ENOENT. Weak,
   so an operating system's user runtime gives its own system calls
   (leeos #13). Flags are newlib's: O_RDONLY 0, O_WRONLY 1, O_RDWR 2,
   O_APPEND 0x8, O_CREAT 0x200, O_TRUNC 0x400. */
__attribute__((weak)) int _open(const char *path, int flags, int mode) {
    (void)path, (void)flags, (void)mode;
    return -1;
}
__attribute__((weak)) int _close(int fd) {
    (void)fd;
    return 0;
}
__attribute__((weak)) long _lseek(int fd, long off, int whence) {
    (void)fd, (void)off, (void)whence;
    return -1;
}

void _exit(int code) {
    *TEST = code == 0 ? 0x5555 : (0x3333 | ((uint32_t)code << 16));
    for (;;) {
    }
}


/* Timer interrupts handled by Lee code. `lee_virt_timer(first)` arms the
   CLINT for `first` ticks from now and waits with interrupts enabled only
   around `wfi`; each timer interrupt calls the Lee function exported as
   `lee_on_timer(k)` (k = 0, 1, …), whose result is the delay to the next
   interrupt, 0 to stop. The results are kept for `lee_virt_tick_log`. */
#define MTIME ((volatile uint64_t *)0x0200BFF8)
#define MTIMECMP ((volatile uint64_t *)0x02004000)
#define LOG_LEN 64

extern void lee_trap_entry(void);

__attribute__((weak)) uint64_t lee_on_timer(uint64_t tick) {
    (void)tick;
    return 0;
}

static volatile uint64_t ticks, running, tick_log[LOG_LEN];

void lee_virt_trap(uint64_t cause, uint64_t epc) {
    if (cause == 0x8000000000000007ULL) {
        uint64_t next = lee_on_timer(ticks);
        if (ticks < LOG_LEN) tick_log[ticks] = next;
        ticks++;
        if (next) {
            *MTIMECMP = *MTIME + next;
        } else {
            *MTIMECMP = UINT64_MAX;
            running = 0;
        }
        return;
    }
    static const char msg[] = "unexpected trap\n";
    _write(1, msg, sizeof msg - 1);
    (void)epc;
    _exit(3);
}

uint64_t lee_virt_timer(uint64_t first) {
    ticks = 0;
    running = 1;
    __asm__ volatile("csrw mtvec, %0" ::"r"(lee_trap_entry));
    *MTIMECMP = *MTIME + first;
    __asm__ volatile("csrs mie, %0" ::"r"(1 << 7));
    while (running) {
        __asm__ volatile("csrsi mstatus, 8\n\twfi\n\tcsrci mstatus, 8" ::: "memory");
    }
    __asm__ volatile("csrc mie, %0" ::"r"(1 << 7));
    return ticks;
}

uint64_t lee_virt_tick_log(uint64_t i) { return i < LOG_LEN ? tick_log[i] : 0; }

/* User-mode tasks. The mechanism is here: contexts, the trap entry
   (`lee_user_trap_entry` in trap.S), `ecall` (a7 = 1: output the byte
   a0, kept per task; a7 = 2: exit), timer preemption. The policy is the
   program's: the Lee function exported as `lee_schedule(cur, alive, n)`
   (alive: a bit per task) picks the next task, `n` for none. */
#include <setjmp.h>
#include <string.h>

#define MAX_TASKS 4
#define OUT_LEN 256

extern void lee_user_trap_entry(void);
extern void lee_user_enter(uint64_t *regs);

__attribute__((weak)) uint64_t lee_schedule(uint64_t cur, uint64_t alive, uint64_t n) {
    for (uint64_t k = 1; k <= n; k++)
        if (alive >> ((cur + k) % n) & 1) return (cur + k) % n;
    return n;
}

static uint64_t lee_virt_task_put(uint64_t t, uint64_t c);

/* System calls, decided by the Lee function exported as
   `lee_syscall(task, a7, a0)`: the result r says what happens, by r % 4:
   0 resume with a0 := r / 4, 1 exit, 2 yield, 3 kill. The default: a7 = 1
   outputs a0 (kept per task), anything else exits. */
__attribute__((weak)) uint64_t lee_syscall(uint64_t t, uint64_t num, uint64_t arg) {
    if (num == 1) {
        lee_virt_task_put(t, arg);
        return 4 * arg;
    }
    return 1;
}

static struct {
    uint64_t regs[32], pc, cause;
    char out[OUT_LEN];
    uint64_t len, steps;
} task[MAX_TASKS];
static uint64_t ntasks, cur_task, alive_mask, quantum, switches;
static uint8_t task_stack[MAX_TASKS][4096] __attribute__((aligned(16)));
static uint8_t trap_stack[4096] __attribute__((aligned(16)));
static jmp_buf kernel_ctx;
uint64_t lee_kernel_tp; /* restored by the trap entry */

uint64_t lee_virt_spawn(uint64_t entry, uint64_t arg) {
    if (ntasks == MAX_TASKS) return MAX_TASKS;
    uint64_t t = ntasks++;
    memset(&task[t], 0, sizeof task[t]);
    task[t].regs[2] = (uint64_t)(task_stack[t] + sizeof task_stack[t]);
    task[t].regs[10] = arg;
    task[t].pc = entry;
    alive_mask |= 1ULL << t;
    return t;
}

static void enter(uint64_t t) {
    cur_task = t;
    *MTIMECMP = *MTIME + quantum;
    __asm__ volatile("csrw mepc, %0" ::"r"(task[t].pc));
    __asm__ volatile("csrc mstatus, %0" ::"r"(3 << 11)); /* MPP = user */
    __asm__ volatile(".word 0x0000100f"); /* fence.i */
    lee_user_enter(task[t].regs);
}

void lee_user_trap(uint64_t *frame, uint64_t cause, uint64_t epc) {
    uint64_t t = cur_task;
    memcpy(task[t].regs, frame, sizeof task[t].regs);
    task[t].pc = epc;
    int resume = 0;
    if (cause == 8) { /* ecall from user mode: the program decides */
        task[t].pc += 4;
        uint64_t r = lee_syscall(t, task[t].regs[17], task[t].regs[10]);
        switch (r % 4) {
        case 0: /* resume, a0 := r / 4 */
            task[t].regs[10] = r / 4;
            resume = 1;
            break;
        case 1: /* exit */
            alive_mask &= ~(1ULL << t);
            break;
        case 2: /* yield */
            break;
        default: /* kill */
            task[t].cause = 8;
            alive_mask &= ~(1ULL << t);
        }
    } else if (cause != 0x8000000000000007ULL) { /* a fault: the task dies */
        task[t].cause = cause;
        alive_mask &= ~(1ULL << t);
    }
    uint64_t next = resume ? t : lee_schedule(t, alive_mask, ntasks);
    if (next >= ntasks || !(alive_mask >> next & 1)) {
        *MTIMECMP = UINT64_MAX;
        longjmp(kernel_ctx, 1);
    }
    if (next != t) switches++;
    if (!resume) *MTIMECMP = *MTIME + quantum;
    memcpy(frame, task[next].regs, sizeof task[next].regs);
    cur_task = next;
    __asm__ volatile("csrw mepc, %0" ::"r"(task[next].pc));
    __asm__ volatile("csrc mstatus, %0" ::"r"(3 << 11));
}

/* Runs the spawned tasks until none is alive; returns the number of
   switches between tasks. */
uint64_t lee_virt_run_user(uint64_t q) {
    quantum = q;
    switches = 0;
    __asm__ volatile("mv %0, tp" : "=r"(lee_kernel_tp));
    /* PMP: user mode may access all memory. */
    __asm__ volatile("csrw pmpaddr0, %0" ::"r"(~0ULL));
    __asm__ volatile("csrw pmpcfg0, %0" ::"r"(0x1FULL));
    if (setjmp(kernel_ctx) == 0) {
        __asm__ volatile("csrw mtvec, %0" ::"r"(lee_user_trap_entry));
        __asm__ volatile("csrw mscratch, %0" ::"r"(trap_stack + sizeof trap_stack));
        __asm__ volatile("csrs mie, %0" ::"r"(1 << 7));
        uint64_t first = lee_schedule(ntasks - 1, alive_mask, ntasks);
        if (first < ntasks) enter(first);
    }
    __asm__ volatile("csrc mie, %0" ::"r"(1 << 7));
    ntasks = 0;
    return switches;
}

/* Appends the byte `c` to task `t`'s output. */
static uint64_t lee_virt_task_put(uint64_t t, uint64_t c) {
    if (t < MAX_TASKS && task[t].len < OUT_LEN) task[t].out[task[t].len++] = (char)c;
    return 0;
}
uint64_t lee_virt_task_put_c(uint64_t t, uint64_t c) { return lee_virt_task_put(t, c); }

/* Byte `i` of task `t`'s output (256 past its end), and its fault cause. */
uint64_t lee_virt_task_out(uint64_t t, uint64_t i) {
    return t < MAX_TASKS && i < task[t].len ? (uint8_t)task[t].out[i] : 256;
}
uint64_t lee_virt_task_cause(uint64_t t) { return t < MAX_TASKS ? task[t].cause : 0; }
