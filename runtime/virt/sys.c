/* The system calls newlib needs, for QEMU `virt` in machine mode: output
   to the 16550 UART, a heap between the program and the stack, exit
   through the test device (pass 0x5555, fail 0x3333 | code << 16). */
#include <errno.h>
#include <stdint.h>
#include <sys/stat.h>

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

int _write(int fd, const char *buf, int n) {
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

void _exit(int code) {
    *TEST = code == 0 ? 0x5555 : (0x3333 | ((uint32_t)code << 16));
    for (;;) {
    }
}

int _read(int fd, char *buf, int n) { (void)fd; (void)buf; (void)n; return 0; }
int _close(int fd) { (void)fd; return -1; }
int _lseek(int fd, int off, int whence) { (void)fd; (void)off; (void)whence; return 0; }
int _fstat(int fd, struct stat *st) { (void)fd; st->st_mode = S_IFCHR; return 0; }
int _isatty(int fd) { (void)fd; return 1; }
int _kill(int pid, int sig) { (void)pid; (void)sig; errno = EINVAL; return -1; }
int _getpid(void) { return 1; }
int _open(const char *p, int f, int m) { (void)p; (void)f; (void)m; return -1; }
int _gettimeofday(void *tv, void *tz) { (void)tv; (void)tz; return -1; }

/* Timer interrupts handled by Rue code. `rue_virt_timer(first)` arms the
   CLINT for `first` ticks from now and waits with interrupts enabled only
   around `wfi`; each timer interrupt calls the Rue function exported as
   `rue_on_timer(k)` (k = 0, 1, …), whose result is the delay to the next
   interrupt, 0 to stop. The results are kept for `rue_virt_tick_log`. */
#define MTIME ((volatile uint64_t *)0x0200BFF8)
#define MTIMECMP ((volatile uint64_t *)0x02004000)
#define LOG_LEN 64

extern void rue_trap_entry(void);

__attribute__((weak)) uint64_t rue_on_timer(uint64_t tick) {
    (void)tick;
    return 0;
}

static volatile uint64_t ticks, running, tick_log[LOG_LEN];

void rue_virt_trap(uint64_t cause, uint64_t epc) {
    if (cause == 0x8000000000000007ULL) {
        uint64_t next = rue_on_timer(ticks);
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

uint64_t rue_virt_timer(uint64_t first) {
    ticks = 0;
    running = 1;
    __asm__ volatile("csrw mtvec, %0" ::"r"(rue_trap_entry));
    *MTIMECMP = *MTIME + first;
    __asm__ volatile("csrs mie, %0" ::"r"(1 << 7));
    while (running) {
        __asm__ volatile("csrsi mstatus, 8\n\twfi\n\tcsrci mstatus, 8" ::: "memory");
    }
    __asm__ volatile("csrc mie, %0" ::"r"(1 << 7));
    return ticks;
}

uint64_t rue_virt_tick_log(uint64_t i) { return i < LOG_LEN ? tick_log[i] : 0; }
