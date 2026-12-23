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
