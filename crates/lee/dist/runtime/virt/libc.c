/* A freestanding C library for Lee programs on QEMU `virt`: what the
   runtime needs, with no newlib. Output goes to the UART through `_write`
   (sys.c), memory comes from `_sbrk`. Files go through `_open`, `_read`,
   `_write`, `_lseek` and `_close`, weak defaults here and in sys.c (no
   files, stdin at its end) and given by an operating system's user runtime (leeos #13).

   Floating point: conversions (`%e`, `strtod`) and the math functions
   compute in `long double`, which on RISC-V is IEEE quad (113-bit
   mantissa, in software through libgcc), then round to double. Results
   are correctly rounded in nearly every case, not proved to be in all. */
#include <errno.h>
#include <limits.h>
#include <math.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int _write(int fd, const char *buf, int n);
int _read(int fd, char *buf, int n);
int _open(const char *path, int flags, int mode);
int _close(int fd);
long _lseek(int fd, long off, int whence);
void *_sbrk(intptr_t inc);
void _exit(int code) __attribute__((noreturn));

int errno;

/* ---- memory and strings ---- */

void *memcpy(void *d, const void *s, size_t n) {
    unsigned char *dp = d;
    const unsigned char *sp = s;
    if (n >= 16 && !(((uintptr_t)dp | (uintptr_t)sp) & 7)) {
        for (; n >= 8; n -= 8, dp += 8, sp += 8) *(uint64_t *)dp = *(const uint64_t *)sp;
    }
    while (n--) *dp++ = *sp++;
    return d;
}

void *memmove(void *d, const void *s, size_t n) {
    unsigned char *dp = d;
    const unsigned char *sp = s;
    if (dp == sp || n == 0) return d;
    if (dp < sp || dp >= sp + n) return memcpy(d, s, n);
    while (n--) dp[n] = sp[n];
    return d;
}

void *memset(void *d, int c, size_t n) {
    unsigned char *dp = d;
    if (n >= 16 && !((uintptr_t)dp & 7)) {
        uint64_t w = (unsigned char)c * 0x0101010101010101ULL;
        for (; n >= 8; n -= 8, dp += 8) *(uint64_t *)dp = w;
    }
    while (n--) *dp++ = (unsigned char)c;
    return d;
}

int memcmp(const void *a, const void *b, size_t n) {
    const unsigned char *x = a, *y = b;
    for (size_t i = 0; i < n; i++)
        if (x[i] != y[i]) return x[i] < y[i] ? -1 : 1;
    return 0;
}

void *memchr(const void *s, int c, size_t n) {
    const unsigned char *p = s;
    for (size_t i = 0; i < n; i++)
        if (p[i] == (unsigned char)c) return (void *)(p + i);
    return NULL;
}

size_t strlen(const char *s) {
    size_t n = 0;
    while (s[n]) n++;
    return n;
}

int strcmp(const char *a, const char *b) {
    while (*a && *a == *b) a++, b++;
    return (unsigned char)*a - (unsigned char)*b;
}

int strncmp(const char *a, const char *b, size_t n) {
    for (; n; n--, a++, b++) {
        if (*a != *b) return (unsigned char)*a - (unsigned char)*b;
        if (!*a) return 0;
    }
    return 0;
}

char *strchr(const char *s, int c) {
    for (;; s++) {
        if (*s == (char)c) return (char *)s;
        if (!*s) return NULL;
    }
}

char *strrchr(const char *s, int c) {
    const char *r = NULL;
    for (;; s++) {
        if (*s == (char)c) r = s;
        if (!*s) return (char *)r;
    }
}

char *strcpy(char *d, const char *s) {
    char *r = d;
    while ((*d++ = *s++)) {
    }
    return r;
}

char *strncpy(char *d, const char *s, size_t n) {
    size_t i = 0;
    for (; i < n && s[i]; i++) d[i] = s[i];
    for (; i < n; i++) d[i] = 0;
    return d;
}

char *strstr(const char *h, const char *n) {
    size_t k = strlen(n);
    for (; *h; h++)
        if (!strncmp(h, n, k)) return (char *)h;
    return k ? NULL : (char *)h;
}

char *strerror(int e) {
    switch (e) {
    case ENOENT: return "no such file or directory";
    case ENOMEM: return "out of memory";
    case EINVAL: return "invalid argument";
    case ENOSYS: return "not supported";
    default: return "error";
    }
}

char *getenv(const char *name) {
    (void)name;
    return NULL;
}

int abs(int x) { return x < 0 ? -x : x; }
long labs(long x) { return x < 0 ? -x : x; }

/* ---- the heap: power-of-two size classes over _sbrk ---- */

/* A block is a 16-byte header (its class) followed by the user's bytes;
   freed blocks go to their class's list. */
static void *heap_free[64];

static unsigned size_class(size_t n) {
    unsigned k = 4;
    while (((size_t)1 << k) < n + 16) k++;
    return k;
}

void *malloc(size_t n) {
    if (n > ((size_t)1 << 40)) {
        errno = ENOMEM;
        return NULL;
    }
    unsigned k = size_class(n);
    uint64_t *b = heap_free[k];
    if (b) {
        heap_free[k] = *(void **)(b + 2);
    } else {
        b = _sbrk((intptr_t)1 << k);
        if (b == (void *)-1) {
            errno = ENOMEM;
            return NULL;
        }
    }
    b[0] = k;
    return b + 2;
}

void free(void *p) {
    if (!p) return;
    uint64_t *b = (uint64_t *)p - 2;
    unsigned k = (unsigned)b[0];
    *(void **)p = heap_free[k];
    heap_free[k] = b;
}

void *calloc(size_t n, size_t size) {
    if (size && n > SIZE_MAX / size) return NULL;
    void *p = malloc(n * size);
    if (p) memset(p, 0, n * size);
    return p;
}

void *realloc(void *p, size_t n) {
    if (!p) return malloc(n);
    uint64_t *b = (uint64_t *)p - 2;
    size_t cap = ((size_t)1 << b[0]) - 16;
    if (n <= cap) return p;
    void *q = malloc(n);
    if (!q) return NULL;
    memcpy(q, p, cap);
    free(p);
    return q;
}

void exit(int code) { _exit(code); }
void _Exit(int code) { _exit(code); }
void abort(void) { _exit(134); }

/* ---- numbers from text ---- */

static int is_space(int c) { return c == ' ' || (c >= '\t' && c <= '\r'); }

unsigned long long strtoull(const char *s, char **end, int base) {
    const char *p = s;
    while (is_space(*p)) p++;
    int neg = 0;
    if (*p == '+' || *p == '-') neg = *p++ == '-';
    if ((base == 0 || base == 16) && p[0] == '0' && (p[1] == 'x' || p[1] == 'X')) {
        p += 2;
        base = 16;
    } else if (base == 0) {
        base = p[0] == '0' ? 8 : 10;
    }
    unsigned long long v = 0;
    const char *start = p;
    for (;; p++) {
        int d = *p >= '0' && *p <= '9'   ? *p - '0'
                : *p >= 'a' && *p <= 'z' ? *p - 'a' + 10
                : *p >= 'A' && *p <= 'Z' ? *p - 'A' + 10
                                         : 99;
        if (d >= base) break;
        v = v * (unsigned)base + (unsigned)d;
    }
    if (end) *end = (char *)(p == start ? s : p);
    return neg ? -v : v;
}

long strtol(const char *s, char **end, int base) { return (long)strtoull(s, end, base); }

int atoi(const char *s) { return (int)strtol(s, NULL, 10); }

/* 10^e in quad precision, by squaring. */
static long double pow10l_(int e) {
    long double r = 1.0L, b = 10.0L;
    unsigned n = (unsigned)(e < 0 ? -e : e);
    while (n) {
        if (n & 1) r *= b;
        b *= b;
        n >>= 1;
    }
    return e < 0 ? 1.0L / r : r;
}

double strtod(const char *s, char **end) {
    const char *p = s;
    while (is_space(*p)) p++;
    int neg = 0;
    if (*p == '+' || *p == '-') neg = *p++ == '-';
    if ((p[0] | 32) == 'i' && (p[1] | 32) == 'n' && (p[2] | 32) == 'f') {
        p += 3;
        if (!strncmp(p, "inity", 5)) p += 5;
        if (end) *end = (char *)p;
        return neg ? -HUGE_VAL : HUGE_VAL;
    }
    if ((p[0] | 32) == 'n' && (p[1] | 32) == 'a' && (p[2] | 32) == 'n') {
        if (end) *end = (char *)(p + 3);
        return NAN;
    }
    uint64_t m = 0;
    int digits = 0, ex = 0, any = 0;
    for (; *p >= '0' && *p <= '9'; p++, any = 1) {
        if (digits < 19) {
            m = m * 10 + (uint64_t)(*p - '0');
            if (m) digits++;
        } else {
            ex++;
        }
    }
    if (*p == '.') {
        p++;
        for (; *p >= '0' && *p <= '9'; p++, any = 1) {
            if (digits < 19) {
                m = m * 10 + (uint64_t)(*p - '0');
                if (m) digits++;
                ex--;
            }
        }
    }
    if (!any) {
        if (end) *end = (char *)s;
        return 0.0;
    }
    if (*p == 'e' || *p == 'E') {
        const char *q = p + 1;
        int eneg = 0;
        if (*q == '+' || *q == '-') eneg = *q++ == '-';
        if (*q >= '0' && *q <= '9') {
            int e = 0;
            for (; *q >= '0' && *q <= '9'; q++)
                if (e < 100000) e = e * 10 + (*q - '0');
            ex += eneg ? -e : e;
            p = q;
        }
    }
    if (end) *end = (char *)p;
    double r;
    if (m == 0 || ex < -400) {
        r = 0.0;
    } else if (ex > 400) {
        r = HUGE_VAL;
    } else {
        r = (double)((long double)m * pow10l_(ex));
    }
    if (r == HUGE_VAL || (r == 0.0 && m)) errno = ERANGE;
    return neg ? -r : r;
}

/* ---- formatted output ---- */

struct out {
    char *buf;
    size_t cap, len;
    FILE *f;
};

static void out_ch(struct out *o, char c) {
    if (o->f) {
        fputc(c, o->f);
    } else if (o->len + 1 < o->cap) {
        o->buf[o->len] = c;
    }
    o->len++;
}

static void out_pad(struct out *o, const char *s, size_t n, int width, int left, char pad) {
    int fill = width > (int)n ? width - (int)n : 0;
    if (!left && pad == '0' && n && (s[0] == '-' || s[0] == '+')) {
        out_ch(o, *s++);
        n--;
    }
    if (!left)
        for (int i = 0; i < fill; i++) out_ch(o, pad);
    for (size_t i = 0; i < n; i++) out_ch(o, s[i]);
    if (left)
        for (int i = 0; i < fill; i++) out_ch(o, ' ');
}

static int utoa_(char *b, unsigned long long v, unsigned base, int upper) {
    char t[24];
    int n = 0;
    do {
        unsigned d = (unsigned)(v % base);
        t[n++] = (char)(d < 10 ? '0' + d : (upper ? 'A' : 'a') + d - 10);
        v /= base;
    } while (v);
    for (int i = 0; i < n; i++) b[i] = t[n - 1 - i];
    return n;
}

/* x ≥ 0 finite as `d.ddd` with `prec` digits after the point and its
   decimal exponent. */
static int fmt_e(char *b, double x, int prec, int *exp10) {
    if (prec > 17) prec = 17;
    if (x == 0.0) {
        b[0] = '0';
        int n = 1;
        if (prec) b[n++] = '.';
        for (int i = 0; i < prec; i++) b[n++] = '0';
        *exp10 = 0;
        return n;
    }
    long double y = x;
    int e = 0;
    /* An estimate of floor(log10 x) from the binary exponent. */
    int be;
    frexp(x, &be);
    e = (int)((be - 1) * 0.30102999566398120);
    y = (long double)x / pow10l_(e);
    while (y >= 10.0L) y /= 10.0L, e++;
    while (y < 1.0L) y *= 10.0L, e--;
    long double scaled = y * pow10l_(prec);
    uint64_t lim = 1;
    for (int i = 0; i <= prec; i++) lim *= 10;
    uint64_t n = (uint64_t)scaled;
    long double frac = scaled - (long double)n;
    if (frac > 0.5L || (frac == 0.5L && (n & 1))) n++;
    if (n >= lim) {
        n /= 10;
        e++;
    }
    char d[24];
    int k = utoa_(d, n, 10, 0);
    int len = 0;
    b[len++] = d[0];
    if (prec) b[len++] = '.';
    for (int i = 1; i < k; i++) b[len++] = d[i];
    *exp10 = e;
    return len;
}

/* x ≥ 0 finite with `prec` digits after the point. Below 2^63 after
   scaling the digits are exact; above, the first 17 significant digits
   are kept and the rest are zeros. */
static int fmt_f(char *b, size_t cap, double x, int prec) {
    if (prec > 17) prec = 17;
    long double y = (long double)x * pow10l_(prec);
    char t[400];
    int n = 0;
    if (y < 9.2e18L) {
        uint64_t v = (uint64_t)y;
        long double frac = y - (long double)v;
        if (frac > 0.5L || (frac == 0.5L && (v & 1))) v++;
        do {
            t[n++] = (char)('0' + v % 10);
            v /= 10;
        } while (v || n <= prec);
    } else {
        int e10;
        char d[32];
        int k = fmt_e(d, x, 16, &e10);
        /* d is "D.DDDDDDDDDDDDDDDD": digits D·10^(e10-16..e10) */
        char dig[17];
        int m = 0;
        for (int i = 0; i < k; i++)
            if (d[i] != '.') dig[m++] = d[i];
        int total = e10 + 1 + prec; /* digits of y */
        if (total > (int)sizeof t) total = (int)sizeof t;
        for (int i = 0; i < total; i++) t[total - 1 - i] = i < m ? dig[i] : '0';
        n = total;
    }
    size_t len = 0;
    for (int i = n - 1; i >= 0 && len + 2 < cap; i--) {
        b[len++] = t[i];
        if (i == prec && prec) b[len++] = '.';
    }
    return (int)len;
}

int vsnprintf(char *s, size_t cap, const char *fmt, va_list ap) {
    struct out o = {s, cap, 0, NULL};
    if ((uintptr_t)s == 1) { /* vfprintf: cap is the FILE */
        o.buf = NULL;
        o.f = (FILE *)cap;
        o.cap = 0;
    }
    for (const char *p = fmt; *p; p++) {
        if (*p != '%') {
            out_ch(&o, *p);
            continue;
        }
        p++;
        int left = 0, plus = 0, space = 0, alt = 0;
        char pad = ' ';
        for (;; p++) {
            if (*p == '-') left = 1;
            else if (*p == '0') pad = '0';
            else if (*p == '+') plus = 1;
            else if (*p == ' ') space = 1;
            else if (*p == '#') alt = 1;
            else break;
        }
        int width = 0, prec = -1;
        if (*p == '*') {
            width = va_arg(ap, int);
            if (width < 0) left = 1, width = -width;
            p++;
        } else {
            while (*p >= '0' && *p <= '9') width = width * 10 + (*p++ - '0');
        }
        if (*p == '.') {
            p++;
            prec = 0;
            if (*p == '*') {
                prec = va_arg(ap, int);
                p++;
            } else {
                while (*p >= '0' && *p <= '9') prec = prec * 10 + (*p++ - '0');
            }
        }
        int lng = 0;
        while (*p == 'l' || *p == 'z' || *p == 'h' || *p == 'j' || *p == 't') {
            if (*p != 'h') lng++;
            p++;
        }
        char b[512];
        int n = 0;
        switch (*p) {
        case 'd':
        case 'i': {
            long long v = lng ? va_arg(ap, long long) : va_arg(ap, int);
            unsigned long long u = v < 0 ? -(unsigned long long)v : (unsigned long long)v;
            if (v < 0) b[n++] = '-';
            else if (plus) b[n++] = '+';
            else if (space) b[n++] = ' ';
            n += utoa_(b + n, u, 10, 0);
            out_pad(&o, b, (size_t)n, width, left, pad);
            break;
        }
        case 'u':
        case 'x':
        case 'X':
        case 'o': {
            unsigned long long v = lng ? va_arg(ap, unsigned long long) : va_arg(ap, unsigned);
            unsigned base = *p == 'u' ? 10 : *p == 'o' ? 8 : 16;
            if (alt && base == 16 && v) b[n++] = '0', b[n++] = *p;
            n += utoa_(b + n, v, base, *p == 'X');
            out_pad(&o, b, (size_t)n, width, left, pad);
            break;
        }
        case 'p': {
            uintptr_t v = (uintptr_t)va_arg(ap, void *);
            b[n++] = '0';
            b[n++] = 'x';
            n += utoa_(b + n, v, 16, 0);
            out_pad(&o, b, (size_t)n, width, left, ' ');
            break;
        }
        case 'c':
            b[0] = (char)va_arg(ap, int);
            out_pad(&o, b, 1, width, left, ' ');
            break;
        case 's': {
            const char *str = va_arg(ap, const char *);
            if (!str) str = "(null)";
            size_t len = 0;
            while ((prec < 0 || len < (size_t)prec) && str[len]) len++;
            out_pad(&o, str, len, width, left, ' ');
            break;
        }
        case 'e':
        case 'E':
        case 'f':
        case 'F':
        case 'g':
        case 'G': {
            double x = va_arg(ap, double);
            char c = *p;
            if (prec < 0) prec = 6;
            if (signbit(x)) b[n++] = '-', x = -x;
            else if (plus) b[n++] = '+';
            else if (space) b[n++] = ' ';
            if (isnan(x) || isinf(x)) {
                const char *w = isnan(x) ? "nan" : "inf";
                for (int i = 0; i < 3; i++)
                    b[n++] = (c >= 'a') ? w[i] : (char)(w[i] - 32);
                out_pad(&o, b, (size_t)n, width, left, ' ');
                break;
            }
            int e10 = 0;
            if (c == 'g' || c == 'G') {
                int P = prec ? prec : 1;
                fmt_e(b + n, x, P - 1, &e10);
                if (e10 < -4 || e10 >= P) {
                    n += fmt_e(b + n, x, P - 1, &e10);
                    if (!alt && memchr(b, '.', (size_t)n)) {
                        while (b[n - 1] == '0') n--;
                        if (b[n - 1] == '.') n--;
                    }
                    c = c == 'g' ? 'e' : 'E';
                    goto exponent;
                }
                n += fmt_f(b + n, sizeof b - (size_t)n, x, P - 1 - e10);
                if (!alt && memchr(b, '.', (size_t)n)) {
                    while (b[n - 1] == '0') n--;
                    if (b[n - 1] == '.') n--;
                }
                out_pad(&o, b, (size_t)n, width, left, pad);
                break;
            }
            if (c == 'f' || c == 'F') {
                n += fmt_f(b + n, sizeof b - (size_t)n, x, prec);
                out_pad(&o, b, (size_t)n, width, left, pad);
                break;
            }
            n += fmt_e(b + n, x, prec, &e10);
        exponent:
            b[n++] = c;
            b[n++] = e10 < 0 ? '-' : '+';
            if (e10 < 0) e10 = -e10;
            if (e10 < 10) b[n++] = '0';
            n += utoa_(b + n, (unsigned)e10, 10, 0);
            out_pad(&o, b, (size_t)n, width, left, pad);
            break;
        }
        case '%':
            out_ch(&o, '%');
            break;
        default:
            out_ch(&o, '%');
            if (*p) out_ch(&o, *p);
            else p--;
        }
    }
    if (o.cap) o.buf[o.len < o.cap ? o.len : o.cap - 1] = 0;
    return (int)o.len;
}

int snprintf(char *s, size_t n, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = vsnprintf(s, n, fmt, ap);
    va_end(ap);
    return r;
}

int sprintf(char *s, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = vsnprintf(s, (size_t)INT_MAX, fmt, ap);
    va_end(ap);
    return r;
}

/* Files (fopen, fread, fwrite, fseek, fclose below; Lee's IO.FS with
   -DLEE_STDIO_FILES): none by default, so fopen fails with ENOENT. Weak,
   so an operating system's runtime gives its own system calls (leeos
   #13); kept here rather than in sys.c, so a kernel that replaces sys.c
   still links. Flags are newlib's: O_RDONLY 0, O_WRONLY 1, O_RDWR 2,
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

/* ---- streams: stdout and stderr are the UART ---- */

struct LEE_FILE {
    int fd, err;
};
static struct LEE_FILE files[3] = {{0, 0}, {1, 0}, {2, 0}};
FILE *stdin = &files[0], *stdout = &files[1], *stderr = &files[2];

/* stdin is read through `_read(0, …)`; stdout and stderr only written. A
   file from fopen reads and writes through its own descriptor. */
static int can_write(FILE *f) { return f->fd != 0; }
static int can_read(FILE *f) { return f->fd != 1 && f->fd != 2; }

int fputc(int c, FILE *f) {
    char ch = (char)c;
    if (!can_write(f) || _write(f->fd, &ch, 1) != 1) {
        f->err = 1;
        return EOF;
    }
    return (unsigned char)c;
}
int putc(int c, FILE *f) { return fputc(c, f); }
int putchar(int c) { return fputc(c, stdout); }

size_t fwrite(const void *p, size_t size, size_t n, FILE *f) {
    if (!can_write(f) || !size) return 0;
    size_t want = size * n, put = 0;
    while (put < want) {
        int r = _write(f->fd, (const char *)p + put, (int)(want - put));
        if (r <= 0) {
            f->err = 1;
            break;
        }
        put += (size_t)r;
    }
    return put / size;
}

int fputs(const char *s, FILE *f) {
    fwrite(s, 1, strlen(s), f);
    return 0;
}

int puts(const char *s) {
    fputs(s, stdout);
    return fputc('\n', stdout) == EOF ? EOF : 0;
}

int vfprintf(FILE *f, const char *fmt, va_list ap) {
    return vsnprintf((char *)1, (size_t)(uintptr_t)f, fmt, ap);
}

int fprintf(FILE *f, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = vfprintf(f, fmt, ap);
    va_end(ap);
    return r;
}

int printf(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = vfprintf(stdout, fmt, ap);
    va_end(ap);
    return r;
}

size_t fread(void *p, size_t size, size_t n, FILE *f) {
    if (!can_read(f) || !size) return 0;
    size_t want = size * n, got = 0;
    while (got < want) {
        int r = _read(f->fd, (char *)p + got, (int)(want - got));
        if (r < 0) f->err = 1;
        if (r <= 0) break;
        got += (size_t)r;
    }
    return got / size;
}
int fflush(FILE *f) { (void)f; return 0; }
FILE *fopen(const char *path, const char *mode) {
    int flags;
    switch (mode[0]) {
    case 'r': flags = 0; break;
    case 'w': flags = 1 | 0x200 | 0x400; break;
    case 'a': flags = 1 | 0x200 | 0x8; break;
    default: errno = EINVAL; return NULL;
    }
    for (const char *m = mode + 1; *m; m++)
        if (*m == '+') flags = (flags & ~3) | 2;
    struct LEE_FILE *f = malloc(sizeof *f);
    if (!f) {
        errno = ENOMEM;
        return NULL;
    }
    int fd = _open(path, flags, 0644);
    if (fd < 0) {
        free(f);
        if (!errno) errno = ENOENT;
        return NULL;
    }
    f->fd = fd;
    f->err = 0;
    return f;
}
int fclose(FILE *f) {
    if (f == stdin || f == stdout || f == stderr) return 0;
    int r = _close(f->fd);
    free(f);
    return r < 0 ? EOF : 0;
}
int fseek(FILE *f, long off, int whence) {
    return _lseek(f->fd, off, whence) < 0 ? -1 : 0;
}
long ftell(FILE *f) { return _lseek(f->fd, 0, SEEK_CUR); }
int fgetc(FILE *f) {
    char c;
    if (!can_read(f) || _read(f->fd, &c, 1) != 1) return EOF;
    return (unsigned char)c;
}
int getchar(void) { return fgetc(stdin); }
int setvbuf(FILE *f, char *buf, int mode, size_t size) {
    (void)f, (void)buf, (void)mode, (void)size;
    return 0;
}
int ferror(FILE *f) { return f->err; }

/* ---- math ---- */

#define LN2L 0.693147180559945309417232121458176568L
#define LN10L 2.30258509299404568401799145468436421L
#define PIL 3.14159265358979323846264338327950288L

static uint64_t bits(double x) {
    uint64_t u;
    memcpy(&u, &x, 8);
    return u;
}

static double from_bits(uint64_t u) {
    double x;
    memcpy(&x, &u, 8);
    return x;
}

double fabs(double x) { return from_bits(bits(x) & ~(1ULL << 63)); }

double sqrt(double x) {
    double r;
    __asm__("fsqrt.d %0, %1" : "=f"(r) : "f"(x));
    return r;
}

static long double sqrtl_(long double x) {
    if (x <= 0) return 0;
    long double r = sqrt((double)x);
    r = 0.5L * (r + x / r);
    r = 0.5L * (r + x / r);
    return r;
}

double trunc(double x) {
    uint64_t u = bits(x);
    int e = (int)((u >> 52) & 0x7ff) - 1023;
    if (e >= 52) return x;
    if (e < 0) return from_bits(u & (1ULL << 63));
    return from_bits(u & ~((1ULL << (52 - e)) - 1));
}

double floor(double x) {
    double t = trunc(x);
    return t > x ? t - 1.0 : t;
}

double ceil(double x) {
    double t = trunc(x);
    return t < x ? t + 1.0 : t;
}

double round(double x) {
    double t = trunc(x);
    double d = x - t;
    if (d >= 0.5) return t + 1.0;
    if (d <= -0.5) return t - 1.0;
    return t;
}

double ldexp(double x, int e) {
    long double r = x;
    while (e > 0) {
        int k = e > 1000 ? 1000 : e;
        for (int i = 0; i < k / 60; i++) r *= 1152921504606846976.0L; /* 2^60 */
        r *= (long double)(1ULL << (k % 60));
        e -= k;
    }
    while (e < 0) {
        int k = -e > 1000 ? 1000 : -e;
        for (int i = 0; i < k / 60; i++) r /= 1152921504606846976.0L;
        r /= (long double)(1ULL << (k % 60));
        e += k;
    }
    return (double)r;
}

double frexp(double x, int *e) {
    uint64_t u = bits(x);
    int be = (int)((u >> 52) & 0x7ff);
    if (x == 0.0 || be == 0x7ff) {
        *e = 0;
        return x;
    }
    if (be == 0) { /* subnormal */
        double y = frexp(x * 18014398509481984.0, e); /* 2^54 */
        *e -= 54;
        return y;
    }
    *e = be - 1022;
    return from_bits((u & ~(0x7ffULL << 52)) | (1022ULL << 52));
}

double fmod(double x, double y) {
    if (isnan(x) || isnan(y) || isinf(x) || y == 0.0) return NAN;
    if (isinf(y)) return x;
    double ax = fabs(x), ay = fabs(y);
    while (ax >= ay) {
        double s = ay;
        /* the largest ay * 2^k ≤ ax: exact */
        while (s <= ax / 2) s *= 2;
        ax -= s;
    }
    return signbit(x) ? -ax : ax;
}

static long double expl_(long double x) {
    if (x > 11400.0L) return 1.0L / 0.0L;
    if (x < -11500.0L) return 0.0L;
    long double kf = x / LN2L;
    long k = (long)(kf < 0 ? kf - 0.5L : kf + 0.5L);
    long double r = x - (long double)k * LN2L;
    long double term = 1.0L, sum = 1.0L;
    for (int i = 1; i < 40; i++) {
        term *= r / i;
        sum += term;
        if (term < 1e-40L && term > -1e-40L) break;
    }
    while (k > 0) {
        int s = k > 60 ? 60 : (int)k;
        sum *= (long double)(1ULL << s);
        k -= s;
    }
    while (k < 0) {
        int s = -k > 60 ? 60 : (int)-k;
        sum /= (long double)(1ULL << s);
        k += s;
    }
    return sum;
}

static long double logl_(long double x) {
    /* x = m 2^e with m in [1/√2, √2) */
    int e = 0;
    while (x >= 2.0L) x /= 2.0L, e++;
    while (x < 1.0L) x *= 2.0L, e--;
    if (x > 1.41421356237309504880168872420969808L) x /= 2.0L, e++;
    long double s = (x - 1.0L) / (x + 1.0L), s2 = s * s, term = s, sum = 0;
    for (int i = 1; i < 200; i += 2) {
        long double t = term / i;
        sum += t;
        if (t < 1e-40L && t > -1e-40L) break;
        term *= s2;
    }
    return 2.0L * sum + e * LN2L;
}

double exp(double x) {
    if (isnan(x)) return x;
    return (double)expl_(x);
}
double exp2(double x) {
    if (isnan(x)) return x;
    return (double)expl_((long double)x * LN2L);
}

double log(double x) {
    if (isnan(x) || x < 0) return NAN;
    if (x == 0) return -HUGE_VAL;
    if (isinf(x)) return x;
    return (double)logl_(x);
}
double log2(double x) {
    if (isnan(x) || x < 0) return NAN;
    if (x == 0) return -HUGE_VAL;
    if (isinf(x)) return x;
    return (double)(logl_(x) / LN2L);
}
double log10(double x) {
    if (isnan(x) || x < 0) return NAN;
    if (x == 0) return -HUGE_VAL;
    if (isinf(x)) return x;
    return (double)(logl_(x) / LN10L);
}

double pow(double x, double y) {
    if (y == 0.0 || x == 1.0) return 1.0;
    if (isnan(x) || isnan(y)) return NAN;
    int yint = trunc(y) == y;
    int odd = yint && fabs(y) < 9007199254740992.0 && fmod(fabs(y), 2.0) == 1.0;
    if (x == 0.0) {
        if (y < 0) return odd ? (signbit(x) ? -HUGE_VAL : HUGE_VAL) : HUGE_VAL;
        return odd ? x : 0.0;
    }
    if (isinf(y)) {
        double ax = fabs(x);
        if (ax == 1.0) return 1.0;
        return (ax > 1.0) == (y > 0) ? HUGE_VAL : 0.0;
    }
    if (isinf(x)) {
        if (x > 0) return y > 0 ? HUGE_VAL : 0.0;
        if (y > 0) return odd ? -HUGE_VAL : HUGE_VAL;
        return odd ? -0.0 : 0.0;
    }
    if (x < 0 && !yint) return NAN;
    long double ax = x < 0 ? -(long double)x : (long double)x;
    long double r;
    if (yint && fabs(y) <= 64) {
        long double b = ax;
        unsigned n = (unsigned)fabs(y);
        r = 1.0L;
        while (n) {
            if (n & 1) r *= b;
            b *= b;
            n >>= 1;
        }
        if (y < 0) r = 1.0L / r;
    } else {
        r = expl_((long double)y * logl_(ax));
    }
    double d = (double)r;
    return x < 0 && odd ? -d : d;
}

double cbrt(double x) {
    if (x == 0.0 || isnan(x) || isinf(x)) return x;
    long double a = x < 0 ? -(long double)x : x;
    long double r = expl_(logl_(a) / 3.0L);
    r = r - (r * r * r - a) / (3.0L * r * r);
    double d = (double)r;
    return x < 0 ? -d : d;
}

double hypot(double x, double y) {
    long double a = x, b = y;
    return (double)sqrtl_(a * a + b * b);
}

/* sin and cos of r with |r| ≤ π/4, by their series. */
static long double sin_k(long double r) {
    long double t = r, s = r, r2 = r * r;
    for (int i = 2; i < 60; i += 2) {
        t *= -r2 / ((long double)i * (i + 1));
        s += t;
        if (t < 1e-40L && t > -1e-40L) break;
    }
    return s;
}
static long double cos_k(long double r) {
    long double t = 1.0L, s = 1.0L, r2 = r * r;
    for (int i = 1; i < 60; i += 2) {
        t *= -r2 / ((long double)i * (i + 1));
        s += t;
        if (t < 1e-40L && t > -1e-40L) break;
    }
    return s;
}

/* x = k π/2 + r with |r| ≤ π/4; returns k mod 4. */
static int reduce(double x, long double *r) {
    long double q = (long double)x / (PIL / 2);
    long double kf = q < 0 ? q - 0.5L : q + 0.5L;
    long double k = (long double)(long long)kf;
    *r = (long double)x - k * (PIL / 2);
    return (int)((long long)k & 3);
}

double sin(double x) {
    if (isnan(x) || isinf(x)) return NAN;
    long double r;
    switch (reduce(x, &r)) {
    case 0: return (double)sin_k(r);
    case 1: return (double)cos_k(r);
    case 2: return (double)-sin_k(r);
    default: return (double)-cos_k(r);
    }
}

double cos(double x) {
    if (isnan(x) || isinf(x)) return NAN;
    long double r;
    switch (reduce(x, &r)) {
    case 0: return (double)cos_k(r);
    case 1: return (double)-sin_k(r);
    case 2: return (double)-cos_k(r);
    default: return (double)sin_k(r);
    }
}

double tan(double x) {
    if (isnan(x) || isinf(x)) return NAN;
    long double r;
    int k = reduce(x, &r);
    long double s = sin_k(r), c = cos_k(r);
    return (double)(k & 1 ? -c / s : s / c);
}

static long double atanl_(long double x) {
    int neg = x < 0;
    if (neg) x = -x;
    int inv = x > 1.0L;
    if (inv) x = 1.0L / x;
    /* halve the argument twice: atan x = 2 atan(x / (1 + √(1 + x²))) */
    for (int i = 0; i < 2; i++) x = x / (1.0L + sqrtl_(1.0L + x * x));
    long double x2 = x * x, t = x, s = 0;
    for (int i = 1; i < 400; i += 2) {
        long double v = t / i;
        s += (i & 2) ? -v : v;
        if (v < 1e-40L) break;
        t *= x2;
    }
    s *= 4.0L;
    if (inv) s = PIL / 2 - s;
    return neg ? -s : s;
}

double atan(double x) {
    if (isnan(x)) return x;
    if (isinf(x)) return x > 0 ? (double)(PIL / 2) : (double)(-PIL / 2);
    return (double)atanl_(x);
}

double atan2(double y, double x) {
    if (isnan(x) || isnan(y)) return NAN;
    if (x == 0.0 && y == 0.0) return signbit(x) ? (signbit(y) ? -M_PI : M_PI) : y;
    if (isinf(x) || isinf(y)) {
        long double ay = isinf(y) ? 1 : 0, ax = isinf(x) ? 1 : 0;
        long double a = ay && ax ? PIL / 4 : ay ? PIL / 2 : 0;
        if (signbit(x)) a = PIL - a;
        return (double)(signbit(y) ? -a : a);
    }
    long double a;
    if (x == 0.0) a = PIL / 2;
    else a = atanl_((long double)fabs(y) / (long double)fabs(x));
    if (signbit(x)) a = PIL - a;
    return (double)(signbit(y) ? -a : a);
}

double asin(double x) {
    if (isnan(x) || x > 1 || x < -1) return NAN;
    long double c = sqrtl_(1.0L - (long double)x * x);
    if (c == 0) return x > 0 ? (double)(PIL / 2) : (double)(-PIL / 2);
    return (double)atanl_((long double)x / c);
}

double acos(double x) {
    if (isnan(x) || x > 1 || x < -1) return NAN;
    long double s = sqrtl_(1.0L - (long double)x * x);
    if (x == 0) return (double)(PIL / 2);
    long double a = atanl_(s / (long double)x);
    return (double)(x < 0 ? a + PIL : a);
}

double sinh(double x) {
    if (isnan(x) || isinf(x) || x == 0) return x;
    long double e = expl_(x);
    return (double)((e - 1.0L / e) / 2);
}
double cosh(double x) {
    if (isnan(x)) return x;
    if (isinf(x)) return HUGE_VAL;
    long double e = expl_(x);
    return (double)((e + 1.0L / e) / 2);
}
double tanh(double x) {
    if (isnan(x) || x == 0) return x;
    if (x > 40) return 1.0;
    if (x < -40) return -1.0;
    long double e = expl_(2.0L * x);
    return (double)((e - 1.0L) / (e + 1.0L));
}

double fmin(double x, double y) {
    if (isnan(x)) return y;
    if (isnan(y)) return x;
    if (x == y) return signbit(x) ? x : y;
    return x < y ? x : y;
}
double fmax(double x, double y) {
    if (isnan(x)) return y;
    if (isnan(y)) return x;
    if (x == y) return signbit(x) ? y : x;
    return x > y ? x : y;
}
