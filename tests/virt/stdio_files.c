/* The operating system's side of tests/virt/stdio_files.lee: a file system
   in memory (fixed-size files) behind the system calls libc.c's stdio uses
   (leeos #13). Built with -DLEE_STDIO_FILES. */
#include <stdint.h>
#include <string.h>

#define UART ((volatile uint8_t *)0x10000000)
#define UART_LSR ((volatile uint8_t *)0x10000005)

enum { NFILE = 4, CAP = 256, NFD = 8 };
static struct { char name[32]; char data[CAP]; int len, used; } fs[NFILE] = {
    {"hello.txt", "hi from the OS\n", 15, 1},
};
static struct { int file, pos, open; } fds[NFD];

int _write(int fd, const char *buf, int n) {
    if (fd <= 2) {
        for (int i = 0; i < n; i++) {
            if (buf[i] == '\n') {
                while (!(*UART_LSR & 0x20)) {
                }
                *UART = '\r';
            }
            while (!(*UART_LSR & 0x20)) {
            }
            *UART = (uint8_t)buf[i];
        }
        return n;
    }
    if (fd >= NFD || !fds[fd].open) return -1;
    int f = fds[fd].file, k = 0;
    while (k < n && fds[fd].pos < CAP) fs[f].data[fds[fd].pos++] = buf[k++];
    if (fds[fd].pos > fs[f].len) fs[f].len = fds[fd].pos;
    return k;
}

int _read(int fd, char *buf, int n) {
    if (fd < 3 || fd >= NFD || !fds[fd].open) return fd == 0 ? 0 : -1;
    int f = fds[fd].file, k = 0;
    while (k < n && fds[fd].pos < fs[f].len) buf[k++] = fs[f].data[fds[fd].pos++];
    return k;
}

int _open(const char *path, int flags, int mode) {
    (void)mode;
    int f = -1;
    for (int i = 0; i < NFILE; i++)
        if (fs[i].used && strcmp(fs[i].name, path) == 0) f = i;
    if (f < 0) {
        if (!(flags & 0x200)) return -1; /* O_CREAT */
        for (int i = 0; i < NFILE && f < 0; i++)
            if (!fs[i].used) f = i;
        if (f < 0 || strlen(path) >= sizeof fs[f].name) return -1;
        strcpy(fs[f].name, path);
        fs[f].used = 1;
        fs[f].len = 0;
    }
    if (flags & 0x400) fs[f].len = 0; /* O_TRUNC */
    for (int fd = 3; fd < NFD; fd++)
        if (!fds[fd].open) {
            fds[fd].open = 1;
            fds[fd].file = f;
            fds[fd].pos = (flags & 0x8) ? fs[f].len : 0; /* O_APPEND */
            return fd;
        }
    return -1;
}

int _close(int fd) {
    if (fd >= 3 && fd < NFD) fds[fd].open = 0;
    return 0;
}

long _lseek(int fd, long off, int whence) {
    if (fd < 3 || fd >= NFD || !fds[fd].open) return -1;
    long base = whence == 0 ? 0 : whence == 1 ? fds[fd].pos : fs[fds[fd].file].len;
    if (base + off < 0 || base + off > CAP) return -1;
    fds[fd].pos = (int)(base + off);
    return fds[fd].pos;
}
