/* The Lee runtime; see lee.h. */
#include "lee.h"

#ifndef LEE_NO_THREADS
#include <pthread.h>
#endif
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <limits.h>
#include <math.h>
/* Bare metal (newlib without an OS) has no file system: the file system
   primitives then fail with "no file system". */
#ifdef LEE_NO_THREADS
#define LEE_NO_FS
#endif
#ifndef LEE_NO_FS
#include <dirent.h>
#include <sys/stat.h>
#include <unistd.h>
#include <poll.h>
#include <fcntl.h>
#include <signal.h>
#include <sys/wait.h>
#include <time.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <netdb.h>
#endif

typedef lee_ctor_t ctor_t;
typedef struct { lee_obj h; lee_fn fn; uint32_t arity, n; rv a[]; } clos_t;
/* A natural number of at least 2^62, little-endian, without leading zeros. */
typedef struct { lee_obj h; uint32_t len; uint32_t d[]; } big_t;
typedef struct { lee_obj h; size_t len, cap; char *s; } str_t;
typedef struct { lee_obj h; size_t size, cap; rv *a; } arr_t;
typedef struct { lee_obj h; size_t size, cap; double *a; } farr_t;

#define OBJ(v) ((lee_obj *)(v))
#define KIND(v) (OBJ(v)->kind)

_Noreturn void lee_panic(const char *msg) {
    fflush(stdout);
    fprintf(stderr, "panic: %s\n", msg);
    exit(1);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) lee_panic("out of memory");
    return p;
}

static void *xrealloc(void *p, size_t n) {
    p = realloc(p, n ? n : 1);
    if (!p) lee_panic("out of memory");
    return p;
}

/* Small objects come from per-size free lists (8-byte classes): the
 * program runs on one thread, and most objects are a few words. */
#ifdef LEE_PLAIN_MALLOC
/* For memory checkers (Guard Malloc): every object goes back to malloc. */
static void *obj_alloc(size_t size) { return xmalloc(size); }
static void obj_release(void *p, size_t size) { (void)size; free(p); }
#else
#define NCLASS 32
void *lee_free_lists[NCLASS + 1];
#define free_lists lee_free_lists

/* Small objects live in 64 KB pages, one size class per page (as in
 * mimalloc and Lean's allocator). A page's free cells are threaded in
 * address order when it is made; `free_lists[k]` is the free list of class
 * k's current page, so allocation is a pop. A freed cell goes back to its
 * own page (found by masking the address), onto the page's list: the
 * current page's list is taken over when its allocation list runs out,
 * and another page with free cells is used next. So cells allocated one
 * after another stay close in memory however the program frees them,
 * which keeps list and tree walks cache- and prefetch-friendly. Pages are
 * never returned to the system. */
#define PAGE_SHIFT 16
#define PAGE_BYTES ((size_t)1 << PAGE_SHIFT)
#define PAGE_HDR 32
typedef lee_page_t page_t;
page_t *lee_cur_page[NCLASS + 1];
#define cur_page lee_cur_page
static page_t *avail_pages[NCLASS + 1];
static char *seg_ptr, *seg_end;

static void *new_page(size_t k) {
    if (seg_ptr == seg_end) {
        /* 64 pages, aligned by hand (plain malloc, for every target). */
        size_t bytes = 64 * PAGE_BYTES;
        uintptr_t m = (uintptr_t)xmalloc(bytes + PAGE_BYTES);
        seg_ptr = (char *)((m + PAGE_BYTES - 1) & ~(uintptr_t)(PAGE_BYTES - 1));
        seg_end = seg_ptr + bytes;
    }
    page_t *pg = (page_t *)seg_ptr;
    seg_ptr += PAGE_BYTES;
    size_t sz = k * 8;
    char *p = (char *)pg + PAGE_HDR, *end = (char *)pg + PAGE_BYTES;
    void *head = NULL, **tail = &head;
    for (; p + sz <= end; p += sz) {
        *tail = p;
        tail = (void **)p;
    }
    *tail = NULL;
    pg->free = NULL;
    pg->next = NULL;
    pg->k = (uint32_t)k;
    pg->queued = 1; /* the current page is not on the available list */
    cur_page[k] = pg;
    return head;
}

/* Class k's allocation list ran out: refill it from the current page's
 * freed cells, else from another page with free cells, else a new page. */
static void *refill(size_t k) {
    page_t *pg = cur_page[k];
    if (pg && pg->free) {
        void *h = pg->free;
        pg->free = NULL;
        return h;
    }
    if (pg) pg->queued = 0;
    while ((pg = avail_pages[k])) {
        avail_pages[k] = pg->next;
        if (pg->free) {
            void *h = pg->free;
            pg->free = NULL;
            pg->queued = 1;
            cur_page[k] = pg;
            return h;
        }
        pg->queued = 0;
    }
    return new_page(k);
}

void lee_page_enqueue(lee_page_t *pg) {
    pg->queued = 1;
    pg->next = avail_pages[pg->k];
    avail_pages[pg->k] = pg;
}

static void *obj_alloc(size_t size) {
    size_t k = (size + 7) / 8;
    if (k <= NCLASS) {
        void *p = free_lists[k];
        if (!p) p = refill(k);
        free_lists[k] = *(void **)p;
        return p;
    }
    return xmalloc(k * 8);
}

static void obj_release(void *p, size_t size) {
    size_t k = (size + 7) / 8;
    if (k <= NCLASS) {
        lee_page_free(p);
    } else {
        free(p);
    }
}
#endif

static void *alloc_obj(size_t size, uint32_t kind, uint32_t tag) {
    lee_obj *o = obj_alloc(size);
    o->rc = 1;
    o->kind = kind;
    o->tag = tag;
    return o;
}

/* ---------------------------------------------------------------------------
 * Reference counting. Freeing walks an explicit stack, so that dropping a
 * long list does not overflow the C stack. */

static size_t obj_size(rv v) {
    switch (KIND(v)) {
    case LEE_CTOR: return sizeof(ctor_t) + ((ctor_t *)v)->h.n * sizeof(rv);
    case LEE_CLOS: return sizeof(clos_t) + ((clos_t *)v)->n * sizeof(rv);
    case LEE_BIG: return sizeof(big_t) + ((big_t *)v)->len * sizeof(uint32_t);
    case LEE_STR: return sizeof(str_t);
    case LEE_FARR: return sizeof(farr_t);
    default: return sizeof(arr_t);
    }
}

static rv *free_stack;
static size_t free_len, free_cap;


static void release(rv v) {
    if (LEE_IS_PTR(v) && OBJ(v)->rc > 0 && --OBJ(v)->rc == 0) {
        if (free_len == free_cap) {
            free_cap = free_cap ? 2 * free_cap : 256;
            free_stack = xrealloc(free_stack, free_cap * sizeof(rv));
        }
        free_stack[free_len++] = v;
    }
}

static void free_one(rv v) {
    switch (KIND(v)) {
    case LEE_CTOR: {
        ctor_t *c = (ctor_t *)v;
        for (uint32_t i = 0; i < c->h.n; i++) release(c->f[i]);
        break;
    }
    case LEE_CLOS: {
        clos_t *c = (clos_t *)v;
        for (uint32_t i = 0; i < c->n; i++) release(c->a[i]);
        break;
    }
    case LEE_STR:
        free(((str_t *)v)->s);
        break;
    case LEE_ARR: {
        arr_t *a = (arr_t *)v;
        for (size_t i = 0; i < a->size; i++) release(a->a[i]);
        free(a->a);
        break;
    }
    case LEE_FARR:
        free(((farr_t *)v)->a);
        break;
    default:
        break;
    }
    obj_release((void *)v, obj_size(v));
}

/* Frees an object whose count just reached zero. */
void lee_free(rv v) {
    size_t base = free_len;
    free_one(v);
    while (free_len > base) free_one(free_stack[--free_len]);
}

void lee_free_shell(rv v, uint64_t mask) {
    ctor_t *c = (ctor_t *)v;
    for (uint32_t i = 0; i < c->h.n; i++)
        if (i >= 64 || !((mask >> i) & 1)) lee_dec(c->f[i]);
    obj_release((void *)v, obj_size(v));
}

static rv mk_ctor(uint32_t tag, uint32_t n);

/* Reuse (Perceus): a unique constructor's cell, its fields `mask` moved
 * out and the others dropped, kept as a token for a constructor built
 * later; 0 when the cell is shared. */
rv lee_take_shell(rv v, uint64_t mask) {
    ctor_t *c = (ctor_t *)v;
    for (uint32_t i = 0; i < c->h.n; i++)
        if (i >= 64 || !((mask >> i) & 1)) lee_dec(c->f[i]);
    return v;
}

void *lee_cell_slow(uint32_t n) { return obj_alloc(sizeof(ctor_t) + n * sizeof(rv)); }

void lee_drop_token(rv t) {
    if (t) obj_release((void *)t, obj_size(t));
}

/* A constructor in the token's cell when it has as many fields, else a
 * new one (the token freed). */
rv lee_ctor_at(rv t, uint32_t tag, uint32_t n, ...) {
    va_list ap;
    rv r;
    if (t && ((ctor_t *)t)->h.n == n && tag < 4096) {
        OBJ(t)->tag = tag;
        r = t;
    } else {
        lee_drop_token(t);
        if (n == 0) return LEE_TAG(tag);
        r = mk_ctor(tag, n);
    }
    va_start(ap, n);
    for (uint32_t i = 0; i < n; i++) ((ctor_t *)r)->f[i] = va_arg(ap, rv);
    va_end(ap);
    return r;
}

rv lee_persist(rv v) {
    if (LEE_IS_PTR(v)) OBJ(v)->rc = 0;
    return v;
}

/* ---------------------------------------------------------------------------
 * Constructors. */

static rv mk_ctor(uint32_t tag, uint32_t n) {
    if (tag >= 4096 || n > 65535) lee_panic("a constructor with too many fields or siblings");
    ctor_t *c = alloc_obj(sizeof(ctor_t) + n * sizeof(rv), LEE_CTOR, tag);
    c->h.n = n;
    return (rv)c;
}

rv lee_ctor(uint32_t tag, uint32_t n, ...) {
    if (n == 0) return LEE_TAG(tag);
    rv r = mk_ctor(tag, n);
    va_list ap;
    va_start(ap, n);
    for (uint32_t i = 0; i < n; i++) ((ctor_t *)r)->f[i] = va_arg(ap, rv);
    va_end(ap);
    return r;
}

static rv ctor2(uint32_t tag, rv a, rv b) {
    rv r = mk_ctor(tag, 2);
    ((ctor_t *)r)->f[0] = a;
    ((ctor_t *)r)->f[1] = b;
    return r;
}

static rv ctor1(uint32_t tag, rv a) {
    rv r = mk_ctor(tag, 1);
    ((ctor_t *)r)->f[0] = a;
    return r;
}

#define BOOL(b) LEE_TAG((b) ? 1 : 0)
#define NIL LEE_TAG(0)
#define CONS(h, t) ctor2(1, (h), (t))
#define SOME(v) ctor1(1, (v))
#define NONE LEE_TAG(0)
/* `Char` is unboxed (crates/lee-vm/src/erase.rs): a character is its code. */
#define MK_CHAR(c) LEE_NAT(c)

static rv str_to_list(str_t *s);
static rv arr_to_list(arr_t *a);
static rv nat_pred(rv v);

uint32_t lee_tag_slow(rv v) {
    if ((v & 3) == 3) return (uint32_t)(v >> 2);
    if (LEE_IS_SMALL(v)) return v == LEE_NAT(0) ? 0 : 1;
    switch (KIND(v)) {
    case LEE_CTOR: return OBJ(v)->tag;
    case LEE_BIG: return 1;
    default: return 0; /* String.mk, Array.mk */
    }
}

rv lee_proj_slow(rv v, uint32_t i) {
    if (LEE_IS_SMALL(v)) return LEE_NAT((v >> 2) - 1);
    switch (KIND(v)) {
    case LEE_CTOR: {
        rv f = ((ctor_t *)v)->f[i];
        lee_inc(f);
        return f;
    }
    case LEE_BIG: return nat_pred(v);
    case LEE_STR: return str_to_list((str_t *)v);
    case LEE_ARR: return arr_to_list((arr_t *)v);
    default: lee_panic("projection from a value that is not data");
    }
}

/* ---------------------------------------------------------------------------
 * Closures. */

static rv mk_clos(lee_fn fn, uint32_t arity, uint32_t n) {
    clos_t *c = alloc_obj(sizeof(clos_t) + n * sizeof(rv), LEE_CLOS, 0);
    c->fn = fn;
    c->arity = arity;
    c->n = n;
    return (rv)c;
}

rv lee_pap(lee_fn fn, uint32_t arity, uint32_t n, ...) {
    rv r = mk_clos(fn, arity, n);
    va_list ap;
    va_start(ap, n);
    for (uint32_t i = 0; i < n; i++) ((clos_t *)r)->a[i] = va_arg(ap, rv);
    va_end(ap);
    return r;
}

rv lee_apply_arr(rv f, uint32_t n, rv *args) {
    while (n > 0) {
        if (!LEE_IS_PTR(f) || KIND(f) != LEE_CLOS) {
            /* An erased function: applying it gives an erased value. */
            for (uint32_t i = 0; i < n; i++) lee_dec(args[i]);
            lee_dec(f);
            return LEE_UNIT;
        }
        clos_t *c = (clos_t *)f;
        uint32_t need = c->arity - c->n;
        int unique = c->h.rc == 1;
        if (n < need) {
            rv r = mk_clos(c->fn, c->arity, c->n + n);
            clos_t *d = (clos_t *)r;
            for (uint32_t i = 0; i < c->n; i++) {
                d->a[i] = c->a[i];
                if (!unique) lee_inc(c->a[i]);
            }
            memcpy(d->a + c->n, args, n * sizeof(rv));
            if (unique) obj_release(c, obj_size(f)); else lee_dec(f);
            return r;
        }
        rv buf[c->arity];
        for (uint32_t i = 0; i < c->n; i++) {
            buf[i] = c->a[i];
            if (!unique) lee_inc(c->a[i]);
        }
        memcpy(buf + c->n, args, need * sizeof(rv));
        lee_fn fn = c->fn;
        if (unique) obj_release(c, obj_size(f)); else lee_dec(f);
        f = fn(buf);
        args += need;
        n -= need;
    }
    return f;
}

rv lee_apply(rv f, uint32_t n, ...) {
    rv args[n ? n : 1];
    va_list ap;
    va_start(ap, n);
    for (uint32_t i = 0; i < n; i++) args[i] = va_arg(ap, rv);
    va_end(ap);
    return lee_apply_arr(f, n, args);
}

/* ---------------------------------------------------------------------------
 * Natural numbers. Small values and values below 2^64 take fast paths;
 * the rest goes through `bn`, a temporary little-endian limb vector. */

typedef struct { uint32_t len; uint32_t *d; } bn;

static void bn_trim(bn *a) {
    while (a->len && a->d[a->len - 1] == 0) a->len--;
}

static bn bn_new(uint32_t len) {
    bn r = {len, xmalloc((len ? len : 1) * sizeof(uint32_t))};
    memset(r.d, 0, (len ? len : 1) * sizeof(uint32_t));
    return r;
}

static bn bn_of(rv v) {
    if (LEE_IS_SMALL(v)) {
        uint64_t x = v >> 2;
        bn r = bn_new(2);
        r.d[0] = (uint32_t)x;
        r.d[1] = (uint32_t)(x >> 32);
        bn_trim(&r);
        return r;
    }
    if (!LEE_IS_PTR(v) || KIND(v) != LEE_BIG) lee_panic("expected a natural number");
    big_t *b = (big_t *)v;
    bn r = bn_new(b->len);
    memcpy(r.d, b->d, b->len * sizeof(uint32_t));
    return r;
}

static rv bn_rv(bn a) {
    bn_trim(&a);
    if (a.len <= 2) {
        uint64_t x = a.len == 0 ? 0 : a.len == 1 ? a.d[0] : ((uint64_t)a.d[1] << 32) | a.d[0];
        if (x <= LEE_SMALL_MAX) {
            free(a.d);
            return LEE_NAT(x);
        }
    }
    big_t *b = alloc_obj(sizeof(big_t) + a.len * sizeof(uint32_t), LEE_BIG, 0);
    b->len = a.len;
    memcpy(b->d, a.d, a.len * sizeof(uint32_t));
    free(a.d);
    return (rv)b;
}

static int bn_cmp(bn a, bn b) {
    bn_trim(&a);
    bn_trim(&b);
    if (a.len != b.len) return a.len < b.len ? -1 : 1;
    for (uint32_t i = a.len; i-- > 0;)
        if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
    return 0;
}

static bn bn_add(bn a, bn b) {
    uint32_t n = (a.len > b.len ? a.len : b.len) + 1;
    bn r = bn_new(n);
    uint64_t carry = 0;
    for (uint32_t i = 0; i < n; i++) {
        uint64_t s = carry + (i < a.len ? a.d[i] : 0) + (i < b.len ? b.d[i] : 0);
        r.d[i] = (uint32_t)s;
        carry = s >> 32;
    }
    return r;
}

/* a - b, for a >= b. */
static bn bn_sub(bn a, bn b) {
    bn r = bn_new(a.len);
    int64_t borrow = 0;
    for (uint32_t i = 0; i < a.len; i++) {
        int64_t s = (int64_t)a.d[i] - (i < b.len ? b.d[i] : 0) - borrow;
        borrow = s < 0;
        r.d[i] = (uint32_t)(s + (borrow ? ((int64_t)1 << 32) : 0));
    }
    return r;
}

static bn bn_mul(bn a, bn b) {
    bn r = bn_new(a.len + b.len);
    for (uint32_t i = 0; i < a.len; i++) {
        uint64_t carry = 0;
        for (uint32_t j = 0; j < b.len; j++) {
            uint64_t t = (uint64_t)a.d[i] * b.d[j] + r.d[i + j] + carry;
            r.d[i + j] = (uint32_t)t;
            carry = t >> 32;
        }
        r.d[i + b.len] += (uint32_t)carry;
    }
    return r;
}

static uint64_t bn_bits(bn a) {
    bn_trim(&a);
    if (a.len == 0) return 0;
    uint32_t top = a.d[a.len - 1];
    uint64_t bits = (uint64_t)(a.len - 1) * 32;
    while (top) {
        bits++;
        top >>= 1;
    }
    return bits;
}

static int bn_bit(bn a, uint64_t i) {
    return (i / 32 < a.len) && ((a.d[i / 32] >> (i % 32)) & 1);
}

/* Long division, one bit at a time; *q and *r are new. b > 0. */
static void bn_divmod(bn a, bn b, bn *q, bn *r) {
    bn_trim(&b);
    *q = bn_new(a.len);
    if (b.len == 1) {
        uint64_t rem = 0;
        for (uint32_t i = a.len; i-- > 0;) {
            uint64_t cur = (rem << 32) | a.d[i];
            q->d[i] = (uint32_t)(cur / b.d[0]);
            rem = cur % b.d[0];
        }
        *r = bn_new(1);
        r->d[0] = (uint32_t)rem;
        return;
    }
    bn rem = bn_new(b.len + 1);
    for (uint64_t i = bn_bits(a); i-- > 0;) {
        /* rem = rem * 2 + bit */
        uint32_t carry = (uint32_t)bn_bit(a, i);
        for (uint32_t k = 0; k < rem.len; k++) {
            uint32_t next = rem.d[k] >> 31;
            rem.d[k] = (rem.d[k] << 1) | carry;
            carry = next;
        }
        if (bn_cmp(rem, b) >= 0) {
            bn t = bn_sub(rem, b);
            memcpy(rem.d, t.d, rem.len * sizeof(uint32_t));
            free(t.d);
            q->d[i / 32] |= (uint32_t)1 << (i % 32);
        }
    }
    *r = rem;
}

static int to_u64(rv v, uint64_t *out) {
    if (LEE_IS_SMALL(v)) {
        *out = v >> 2;
        return 1;
    }
    if (LEE_IS_PTR(v) && KIND(v) == LEE_BIG && ((big_t *)v)->len <= 2) {
        big_t *b = (big_t *)v;
        *out = ((uint64_t)b->d[1] << 32) | b->d[0];
        return 1;
    }
    return 0;
}

static rv from_u128(unsigned __int128 x) {
    if (x <= LEE_SMALL_MAX) return LEE_NAT((uint64_t)x);
    if (x >> 64 == 0) {
        /* Two limbs, straight from the object allocator: a Float's bits. */
        big_t *b = alloc_obj(sizeof(big_t) + 2 * sizeof(uint32_t), LEE_BIG, 0);
        b->len = 2;
        b->d[0] = (uint32_t)x;
        b->d[1] = (uint32_t)(x >> 32);
        return (rv)b;
    }
    bn r = bn_new(4);
    for (int i = 0; i < 4; i++) r.d[i] = (uint32_t)(x >> (32 * i));
    return bn_rv(r);
}

/* Index arguments: a value too large for size_t is SIZE_MAX. */
static size_t to_index(rv v) {
    uint64_t x;
    if (to_u64(v, &x) && x < SIZE_MAX) return (size_t)x;
    return SIZE_MAX;
}

static rv nat_pred(rv v) {
    bn a = bn_of(v), one = bn_new(1);
    one.d[0] = 1;
    rv r = bn_rv(bn_sub(a, one));
    free(a.d);
    free(one.d);
    return r;
}

rv lee_nat_dec(const char *digits) {
    bn r = bn_new(1);
    for (const char *p = digits; *p; p++) {
        bn ten = bn_new(1), d = bn_new(1);
        ten.d[0] = 10;
        d.d[0] = (uint32_t)(*p - '0');
        bn m = bn_mul(r, ten);
        bn s = bn_add(m, d);
        free(r.d);
        free(m.d);
        free(ten.d);
        free(d.d);
        r = s;
    }
    return lee_persist(bn_rv(r));
}

typedef bn (*bn_op)(bn, bn);

static rv nat_slow(rv a, rv b, bn_op op) {
    bn x = bn_of(a), y = bn_of(b);
    rv r = bn_rv(op(x, y));
    free(x.d);
    free(y.d);
    lee_dec(a);
    lee_dec(b);
    return r;
}

uint64_t lee_ffi_arg(rv a) {
    uint64_t x;
    if (!to_u64(a, &x)) lee_panic("ffi: an argument does not fit in 64 bits");
    lee_dec(a);
    return x;
}

rv lee_ffi_ret(uint64_t x) { return from_u128(x); }

uint64_t lee_callback(uint64_t f, uint32_t n, ...) {
    rv args[8];
    if (n > 8) lee_panic("ffi: a callback takes at most 8 arguments");
    va_list ap;
    va_start(ap, n);
    for (uint32_t i = 0; i < n; i++) args[i] = lee_ffi_ret(va_arg(ap, uint64_t));
    va_end(ap);
    rv g = (rv)f;
    lee_inc(g);
    return lee_ffi_arg(lee_apply_arr(g, n, args));
}

rv lee_Nat_add_big(rv a, rv b) {
    uint64_t x, y;
    if (to_u64(a, &x) && to_u64(b, &y)) {
        lee_dec(a);
        lee_dec(b);
        return from_u128((unsigned __int128)x + y);
    }
    return nat_slow(a, b, bn_add);
}

static bn bn_monus(bn a, bn b) {
    if (bn_cmp(a, b) <= 0) return bn_new(1);
    return bn_sub(a, b);
}

rv lee_Nat_sub_big(rv a, rv b) {
    uint64_t x, y;
    if (to_u64(a, &x) && to_u64(b, &y)) {
        lee_dec(a);
        lee_dec(b);
        return from_u128(x > y ? x - y : 0);
    }
    return nat_slow(a, b, bn_monus);
}

rv lee_Nat_mul_big(rv a, rv b) {
    uint64_t x, y;
    if (to_u64(a, &x) && to_u64(b, &y)) {
        lee_dec(a);
        lee_dec(b);
        return from_u128((unsigned __int128)x * y);
    }
    return nat_slow(a, b, bn_mul);
}

static bn bn_div(bn a, bn b) {
    bn q, r;
    if (bn_bits(b) == 0) return bn_new(1);
    bn_divmod(a, b, &q, &r);
    free(r.d);
    return q;
}

static bn bn_mod(bn a, bn b) {
    bn q, r;
    if (bn_bits(b) == 0) {
        bn c = bn_new(a.len);
        memcpy(c.d, a.d, a.len * sizeof(uint32_t));
        return c;
    }
    bn_divmod(a, b, &q, &r);
    free(q.d);
    return r;
}

rv lee_Nat_div_big(rv a, rv b) {
    uint64_t x, y;
    if (to_u64(a, &x) && to_u64(b, &y)) {
        lee_dec(a);
        lee_dec(b);
        return from_u128(y == 0 ? 0 : x / y);
    }
    return nat_slow(a, b, bn_div);
}

rv lee_Nat_mod_big(rv a, rv b) {
    uint64_t x, y;
    if (to_u64(a, &x) && to_u64(b, &y)) {
        lee_dec(a);
        lee_dec(b);
        return from_u128(y == 0 ? x : x % y);
    }
    return nat_slow(a, b, bn_mod);
}

#define POW_MAX_BITS ((uint64_t)1 << 32)

rv lee_Nat_pow(rv a, rv b) {
    bn base = bn_of(a);
    uint64_t e;
    lee_dec(a);
    if (!to_u64(b, &e)) e = UINT64_MAX;
    lee_dec(b);
    bn r = bn_new(1);
    r.d[0] = 1;
    if (bn_bits(base) <= 1) {
        /* 0^e and 1^e */
        if (bn_bits(base) == 0 && e > 0) r.d[0] = 0;
        free(base.d);
        return bn_rv(r);
    }
    while (e > 0) {
        if (e & 1) {
            bn t = bn_mul(r, base);
            free(r.d);
            r = t;
            if (bn_bits(r) > POW_MAX_BITS) lee_panic("runtime error: `Nat.pow` result too large");
        }
        e >>= 1;
        if (e > 0) {
            if (bn_bits(base) * 2 > POW_MAX_BITS + 1) lee_panic("runtime error: `Nat.pow` result too large");
            bn t = bn_mul(base, base);
            free(base.d);
            base = t;
        }
    }
    free(base.d);
    return bn_rv(r);
}

static int nat_cmp(rv a, rv b) {
    if (LEE_IS_SMALL(a) && LEE_IS_SMALL(b)) return a < b ? -1 : a > b;
    bn x = bn_of(a), y = bn_of(b);
    int c = bn_cmp(x, y);
    free(x.d);
    free(y.d);
    return c;
}

rv lee_Nat_beq_big(rv a, rv b) {
    int c = nat_cmp(a, b);
    lee_dec(a);
    lee_dec(b);
    return BOOL(c == 0);
}

rv lee_Nat_ble_big(rv a, rv b) {
    int c = nat_cmp(a, b);
    lee_dec(a);
    lee_dec(b);
    return BOOL(c <= 0);
}

rv lee_Nat_decEq(rv a, rv b) {
    int c = nat_cmp(a, b);
    lee_dec(a);
    lee_dec(b);
    return LEE_TAG(c == 0); /* `Decidable` without its proof */
}

rv lee_Nat_succ(rv a) {
    if (LEE_IS_SMALL(a) && (a >> 2) < LEE_SMALL_MAX) return a + 4;
    return lee_Nat_add(a, LEE_NAT(1));
}

static rv mk_str(const char *s, size_t len) {
    str_t *r = alloc_obj(sizeof(str_t), LEE_STR, 0);
    r->len = len;
    r->cap = len;
    r->s = xmalloc(len);
    memcpy(r->s, s, len);
    return (rv)r;
}

rv lee_Nat_repr(rv a) {
    char buf[32];
    if (LEE_IS_SMALL(a)) {
        /* Digits from the right: no printf on this hot path. */
        unsigned long long v = (unsigned long long)(a >> 2);
        char *p = buf + sizeof buf;
        do {
            *--p = (char)('0' + v % 10);
            v /= 10;
        } while (v);
        return mk_str(p, (size_t)(buf + sizeof buf - p));
    }
    bn x = bn_of(a);
    lee_dec(a);
    /* Chunks of nine digits, least significant first. */
    size_t cap = x.len * 10 + 16, n = 0;
    uint32_t *chunks = xmalloc(cap * sizeof(uint32_t));
    while (bn_bits(x) > 0) {
        uint64_t rem = 0;
        for (uint32_t i = x.len; i-- > 0;) {
            uint64_t cur = (rem << 32) | x.d[i];
            x.d[i] = (uint32_t)(cur / 1000000000u);
            rem = cur % 1000000000u;
        }
        chunks[n++] = (uint32_t)rem;
    }
    free(x.d);
    char *out = xmalloc(n * 9 + 1);
    size_t len = (size_t)sprintf(out, "%u", chunks[n - 1]);
    for (size_t i = n - 1; i-- > 0;) len += (size_t)sprintf(out + len, "%09u", chunks[i]);
    free(chunks);
    rv r = mk_str(out, len);
    free(out);
    return r;
}

static bn bn_land(bn a, bn b) {
    uint32_t n = a.len < b.len ? a.len : b.len;
    bn r = bn_new(n);
    for (uint32_t i = 0; i < n; i++) r.d[i] = a.d[i] & b.d[i];
    return r;
}

static bn bn_lor_xor(bn a, bn b, int xor) {
    uint32_t n = a.len > b.len ? a.len : b.len;
    bn r = bn_new(n);
    for (uint32_t i = 0; i < n; i++) {
        uint32_t x = i < a.len ? a.d[i] : 0, y = i < b.len ? b.d[i] : 0;
        r.d[i] = xor ? x ^ y : x | y;
    }
    return r;
}

static bn bn_lor(bn a, bn b) { return bn_lor_xor(a, b, 0); }
static bn bn_xor(bn a, bn b) { return bn_lor_xor(a, b, 1); }

rv lee_Nat_land(rv a, rv b) {
    if (LEE_IS_SMALL(a) && LEE_IS_SMALL(b)) return a & b;
    return nat_slow(a, b, bn_land);
}

rv lee_Nat_lor(rv a, rv b) {
    if (LEE_IS_SMALL(a) && LEE_IS_SMALL(b)) return a | b;
    return nat_slow(a, b, bn_lor);
}

rv lee_Nat_xor(rv a, rv b) {
    if (LEE_IS_SMALL(a) && LEE_IS_SMALL(b)) return LEE_NAT((a >> 2) ^ (b >> 2));
    return nat_slow(a, b, bn_xor);
}

rv lee_Nat_shiftLeft(rv a, rv b) {
    uint64_t k;
    bn x = bn_of(a);
    lee_dec(a);
    int ok = to_u64(b, &k);
    lee_dec(b);
    if (bn_bits(x) == 0) {
        free(x.d);
        return LEE_NAT(0);
    }
    if (!ok || bn_bits(x) + k > POW_MAX_BITS) lee_panic("runtime error: `Nat.shiftLeft` result too large");
    uint32_t limbs = (uint32_t)(k / 32), bits = (uint32_t)(k % 32);
    bn r = bn_new(x.len + limbs + 1);
    for (uint32_t i = 0; i < x.len; i++) {
        uint64_t t = (uint64_t)x.d[i] << bits;
        r.d[i + limbs] |= (uint32_t)t;
        r.d[i + limbs + 1] |= (uint32_t)(t >> 32);
    }
    free(x.d);
    return bn_rv(r);
}

rv lee_Nat_shiftRight(rv a, rv b) {
    uint64_t k;
    int ok = to_u64(b, &k);
    lee_dec(b);
    if (LEE_IS_SMALL(a)) return LEE_NAT(ok && k < 64 ? (a >> 2) >> k : 0);
    bn x = bn_of(a);
    lee_dec(a);
    if (!ok || k / 32 >= x.len) {
        free(x.d);
        return LEE_NAT(0);
    }
    uint32_t limbs = (uint32_t)(k / 32), bits = (uint32_t)(k % 32);
    bn r = bn_new(x.len - limbs);
    for (uint32_t i = 0; i < r.len; i++) {
        uint64_t t = x.d[i + limbs];
        if (i + limbs + 1 < x.len) t |= (uint64_t)x.d[i + limbs + 1] << 32;
        r.d[i] = (uint32_t)(t >> bits);
    }
    free(x.d);
    return bn_rv(r);
}

/* ---------------------------------------------------------------------------
 * Strings: UTF-8; `Char` is `Char.mk n`. */

static str_t *as_str(rv v) {
    if (!LEE_IS_PTR(v) || KIND(v) != LEE_STR) lee_panic("runtime error: expected a string");
    return (str_t *)v;
}

static uint32_t char_of(rv c) {
    return LEE_IS_SMALL(c) ? (uint32_t)(c >> 2) : 0xFFFD;
}

/* Decodes one character at s[*i], advancing *i. */
static uint32_t utf8_next(const char *s, size_t len, size_t *i) {
    unsigned char c = (unsigned char)s[*i];
    uint32_t cp;
    int extra;
    if (c < 0x80) { cp = c; extra = 0; }
    else if ((c >> 5) == 6) { cp = c & 0x1F; extra = 1; }
    else if ((c >> 4) == 14) { cp = c & 0x0F; extra = 2; }
    else { cp = c & 0x07; extra = 3; }
    (*i)++;
    while (extra-- > 0 && *i < len) cp = (cp << 6) | ((unsigned char)s[(*i)++] & 0x3F);
    return cp;
}

static size_t utf8_put(char *out, uint32_t c) {
    if (c < 0x80) { out[0] = (char)c; return 1; }
    if (c < 0x800) { out[0] = (char)(0xC0 | (c >> 6)); out[1] = (char)(0x80 | (c & 0x3F)); return 2; }
    if (c < 0x10000) {
        out[0] = (char)(0xE0 | (c >> 12));
        out[1] = (char)(0x80 | ((c >> 6) & 0x3F));
        out[2] = (char)(0x80 | (c & 0x3F));
        return 3;
    }
    out[0] = (char)(0xF0 | (c >> 18));
    out[1] = (char)(0x80 | ((c >> 12) & 0x3F));
    out[2] = (char)(0x80 | ((c >> 6) & 0x3F));
    out[3] = (char)(0x80 | (c & 0x3F));
    return 4;
}

/* Byte offset of character `n` (or the end). */
static size_t utf8_offset(str_t *s, size_t n) {
    size_t i = 0;
    while (n > 0 && i < s->len) {
        utf8_next(s->s, s->len, &i);
        n--;
    }
    return i;
}

rv lee_str_lit(const char *utf8, size_t len) { return lee_persist(mk_str(utf8, len)); }

static rv str_to_list(str_t *s) {
    size_t n = 0, i = 0;
    uint32_t *cs = xmalloc((s->len + 1) * sizeof(uint32_t));
    while (i < s->len) cs[n++] = utf8_next(s->s, s->len, &i);
    rv l = NIL;
    while (n > 0) l = CONS(MK_CHAR(cs[--n]), l);
    free(cs);
    return l;
}

/* A string that may be changed: `s` itself when unshared. */
static str_t *str_unique(rv s) {
    str_t *t = as_str(s);
    if (t->h.rc == 1) return t;
    str_t *c = (str_t *)mk_str(t->s, t->len);
    lee_dec(s);
    return c;
}

static void str_reserve(str_t *s, size_t extra) {
    if (s->len + extra > s->cap) {
        s->cap = (s->len + extra) * 2;
        s->s = xrealloc(s->s, s->cap);
    }
}

rv lee_String_append(rv a, rv b) {
    str_t *y = as_str(b);
    str_t *x = str_unique(a);
    str_reserve(x, y->len);
    memcpy(x->s + x->len, y->s, y->len);
    x->len += y->len;
    lee_dec(b);
    return (rv)x;
}

rv lee_String_push(rv s, rv c) {
    uint32_t ch = char_of(c);
    lee_dec(c);
    str_t *x = str_unique(s);
    str_reserve(x, 4);
    x->len += utf8_put(x->s + x->len, ch);
    return (rv)x;
}

rv lee_String_length(rv s) {
    str_t *t = as_str(s);
    size_t n = 0;
    for (size_t i = 0; i < t->len; i++) n += ((unsigned char)t->s[i] & 0xC0) != 0x80;
    lee_dec(s);
    return LEE_NAT(n);
}

rv lee_String_toList(rv s) {
    rv l = str_to_list(as_str(s));
    lee_dec(s);
    return l;
}

rv lee_String_ofList(rv l) {
    size_t cap = 16, len = 0;
    char *buf = xmalloc(cap);
    for (rv p = l; LEE_IS_PTR(p); p = ((ctor_t *)p)->f[1]) {
        if (len + 4 > cap) buf = xrealloc(buf, cap *= 2);
        len += utf8_put(buf + len, char_of(((ctor_t *)p)->f[0]));
    }
    lee_dec(l);
    rv r = mk_str(buf, len);
    free(buf);
    return r;
}

rv lee_String_singleton(rv c) {
    char buf[4];
    size_t n = utf8_put(buf, char_of(c));
    lee_dec(c);
    return mk_str(buf, n);
}

rv lee_String_beq(rv a, rv b) {
    str_t *x = as_str(a), *y = as_str(b);
    int eq = x->len == y->len && memcmp(x->s, y->s, x->len) == 0;
    lee_dec(a);
    lee_dec(b);
    return BOOL(eq);
}

rv lee_String_get_q(rv s, rv i) {
    str_t *t = as_str(s);
    size_t n = to_index(i);
    lee_dec(i);
    size_t off = utf8_offset(t, n);
    rv r = NONE;
    if (n != SIZE_MAX && off < t->len) r = SOME(MK_CHAR(utf8_next(t->s, t->len, &off)));
    lee_dec(s);
    return r;
}

static rv str_slice(rv s, size_t b, size_t e) {
    str_t *t = as_str(s);
    size_t ob = utf8_offset(t, b), oe = e < b ? ob : utf8_offset(t, e);
    rv r = mk_str(t->s + ob, oe > ob ? oe - ob : 0);
    lee_dec(s);
    return r;
}

rv lee_String_take(rv s, rv n) {
    size_t k = to_index(n);
    lee_dec(n);
    return str_slice(s, 0, k);
}

rv lee_String_drop(rv s, rv n) {
    size_t k = to_index(n);
    lee_dec(n);
    return str_slice(s, k, SIZE_MAX);
}

rv lee_String_extract(rv s, rv b, rv e) {
    size_t x = to_index(b), y = to_index(e);
    lee_dec(b);
    lee_dec(e);
    return str_slice(s, x, y);
}

rv lee_String_isPrefixOf(rv p, rv s) {
    str_t *x = as_str(p), *y = as_str(s);
    int ok = x->len <= y->len && memcmp(x->s, y->s, x->len) == 0;
    lee_dec(p);
    lee_dec(s);
    return BOOL(ok);
}

rv lee_String_hash(rv s) {
    /* The same function as `String.hashAux` in lib/core. */
    str_t *t = as_str(s);
    unsigned __int128 h = 7;
    size_t i = 0;
    while (i < t->len) h = (h * 31 + utf8_next(t->s, t->len, &i)) % 18446744073709551557ull;
    lee_dec(s);
    return from_u128(h);
}

/* ---------------------------------------------------------------------------
 * Arrays. */

static arr_t *mk_arr(size_t cap) {
    arr_t *a = alloc_obj(sizeof(arr_t), LEE_ARR, 0);
    a->size = 0;
    a->cap = cap;
    a->a = xmalloc((cap ? cap : 1) * sizeof(rv));
    return a;
}

static arr_t *as_arr(rv v) {
    if (!LEE_IS_PTR(v) || KIND(v) != LEE_ARR) lee_panic("runtime error: expected an array");
    return (arr_t *)v;
}

static arr_t *arr_unique(rv v) {
    arr_t *a = as_arr(v);
    if (a->h.rc == 1) return a;
    arr_t *c = mk_arr(a->size);
    for (size_t i = 0; i < a->size; i++) {
        c->a[i] = a->a[i];
        lee_inc(a->a[i]);
    }
    c->size = a->size;
    lee_dec(v);
    return c;
}

static rv arr_to_list(arr_t *a) {
    rv l = NIL;
    for (size_t i = a->size; i-- > 0;) {
        lee_inc(a->a[i]);
        l = CONS(a->a[i], l);
    }
    return l;
}

rv lee_Array_ofList(rv ty, rv l) {
    arr_t *a = mk_arr(8);
    for (rv p = l; LEE_IS_PTR(p); p = ((ctor_t *)p)->f[1]) {
        if (a->size == a->cap) a->a = xrealloc(a->a, (a->cap *= 2) * sizeof(rv));
        rv h = ((ctor_t *)p)->f[0];
        lee_inc(h);
        a->a[a->size++] = h;
    }
    lee_dec(l);
    lee_dec(ty);
    return (rv)a;
}

rv lee_Array_empty(rv ty) {
    lee_dec(ty);
    return (rv)mk_arr(0);
}

rv lee_Array_size(rv ty, rv a) {
    size_t n = as_arr(a)->size;
    lee_dec(ty);
    lee_dec(a);
    return LEE_NAT(n);
}

rv lee_Array_get_x(rv ty, rv inst, rv a, rv i) {
    arr_t *x = as_arr(a);
    size_t k = to_index(i);
    if (k >= x->size) lee_panic("Array.get!: index out of bounds");
    rv r = x->a[k];
    lee_inc(r);
    lee_dec(ty);
    lee_dec(inst);
    lee_dec(a);
    lee_dec(i);
    return r;
}

rv lee_Array_getD(rv ty, rv a, rv i, rv d) {
    arr_t *x = as_arr(a);
    size_t k = to_index(i);
    rv r;
    if (k < x->size) {
        r = x->a[k];
        lee_inc(r);
        lee_dec(d);
    } else {
        r = d;
    }
    lee_dec(ty);
    lee_dec(a);
    lee_dec(i);
    return r;
}

rv lee_Array_get_q(rv ty, rv a, rv i) {
    arr_t *x = as_arr(a);
    size_t k = to_index(i);
    rv r = NONE;
    if (k < x->size) {
        lee_inc(x->a[k]);
        r = SOME(x->a[k]);
    }
    lee_dec(ty);
    lee_dec(a);
    lee_dec(i);
    return r;
}

rv lee_Array_set_x(rv ty, rv a, rv i, rv v) {
    size_t k = to_index(i);
    lee_dec(ty);
    lee_dec(i);
    if (k >= as_arr(a)->size) {
        lee_dec(v);
        return a;
    }
    arr_t *x = arr_unique(a);
    lee_dec(x->a[k]);
    x->a[k] = v;
    return (rv)x;
}

rv lee_Array_push(rv ty, rv a, rv v) {
    lee_dec(ty);
    arr_t *x = arr_unique(a);
    if (x->size == x->cap) x->a = xrealloc(x->a, (x->cap = x->cap * 2 + 4) * sizeof(rv));
    x->a[x->size++] = v;
    return (rv)x;
}

rv lee_Array_pop(rv ty, rv a) {
    lee_dec(ty);
    arr_t *x = arr_unique(a);
    if (x->size > 0) lee_dec(x->a[--x->size]);
    return (rv)x;
}

/* ---------------------------------------------------------------------------
 * IO: an action takes the world (an erased value) as its last argument. */

static int g_argc;
static char **g_argv;

rv lee_IO_print(rv s, rv w) {
    str_t *t = as_str(s);
    fwrite(t->s, 1, t->len, stdout);
    lee_dec(s);
    lee_dec(w);
    return LEE_UNIT;
}

rv lee_IO_println(rv s, rv w) {
    lee_IO_print(s, w);
    fputc('\n', stdout);
#ifdef LEE_NO_THREADS
    /* Bare metal: other output (a device driver in Lee) may follow. */
    fflush(stdout);
#endif
    return LEE_UNIT;
}

rv lee_IO_getLine(rv w) {
    lee_dec(w);
    fflush(stdout);
    size_t cap = 128, len = 0;
    char *buf = xmalloc(cap);
    int c;
    while ((c = getchar()) != EOF && c != '\n') {
        if (len == cap) buf = xrealloc(buf, cap *= 2);
        buf[len++] = (char)c;
    }
    rv r = mk_str(buf, len);
    free(buf);
    return r;
}

rv lee_IO_getArgs(rv w) {
    lee_dec(w);
    rv l = NIL;
    for (int i = g_argc; i-- > 1;) l = CONS(mk_str(g_argv[i], strlen(g_argv[i])), l);
    return l;
}

static char *c_path(rv path) {
    str_t *p = as_str(path);
    char *s = xmalloc(p->len + 1);
    memcpy(s, p->s, p->len);
    s[p->len] = 0;
    return s;
}

rv lee_IO_readFile(rv path, rv w) {
    lee_dec(w);
    char *p = c_path(path);
    lee_dec(path);
    FILE *f = fopen(p, "rb");
    if (!f) {
        fprintf(stderr, "runtime error: cannot read %s\n", p);
        exit(1);
    }
    size_t cap = 4096, len = 0, n;
    char *buf = xmalloc(cap);
    while ((n = fread(buf + len, 1, cap - len, f)) > 0) {
        len += n;
        if (len == cap) buf = xrealloc(buf, cap *= 2);
    }
    fclose(f);
    free(p);
    rv r = mk_str(buf, len);
    free(buf);
    return r;
}

rv lee_IO_writeFile(rv path, rv s, rv w) {
    lee_dec(w);
    char *p = c_path(path);
    lee_dec(path);
    FILE *f = fopen(p, "wb");
    str_t *t = as_str(s);
    if (!f || fwrite(t->s, 1, t->len, f) != t->len) {
        fprintf(stderr, "runtime error: cannot write %s\n", p);
        exit(1);
    }
    fclose(f);
    free(p);
    lee_dec(s);
    return LEE_UNIT;
}

rv lee_IO_eprint(rv s, rv w) {
    lee_dec(w);
    fflush(stdout);
    str_t *t = as_str(s);
    fwrite(t->s, 1, t->len, stderr);
    lee_dec(s);
    return LEE_UNIT;
}

rv lee_IO_exit(rv code, rv w) {
    lee_dec(w);
    uint64_t c = lee_ffi_arg(code);
    exit((int)(c > 255 ? 255 : c));
}

/* The last file system primitive's error, as `IO.errno` and `IO.errmsg`
   give it; the codes are `IO.ErrorKind`'s (lib/core/IO.lee). */
static uint64_t g_io_code;
static char g_io_msg[256];

#if !defined(LEE_NO_FS) || defined(LEE_STDIO_FILES)
static void io_ok(void) {
    g_io_code = 0;
    g_io_msg[0] = 0;
}
#endif

static void io_fail(int e, const char *msg) {
    switch (e) {
    case ENOENT: g_io_code = 1; break;
    case EACCES: case EPERM: g_io_code = 2; break;
    case EEXIST: g_io_code = 3; break;
    case EISDIR: g_io_code = 4; break;
    case ENOTDIR: g_io_code = 5; break;
    case ENOTEMPTY: g_io_code = 6; break;
    default: g_io_code = 7;
    }
    snprintf(g_io_msg, sizeof g_io_msg, "%s", msg ? msg : strerror(e));
}

rv lee_IO_errno(rv w) {
    lee_dec(w);
    return LEE_NAT(g_io_code);
}

rv lee_IO_errmsg(rv w) {
    lee_dec(w);
    return mk_str(g_io_msg, strlen(g_io_msg));
}

/* Reading and writing file contents. On bare metal (`LEE_NO_FS`) they
   are kept when `LEE_STDIO_FILES` is defined (`-DLEE_STDIO_FILES` in
   `[ffi] build`): newlib's stdio then calls the operating system's
   `_open`, `_read`, `_write`, `_lseek` and `_close` (leeos #13).
   Directories, sockets and processes still fail with "no file system". */
#if !defined(LEE_NO_FS) || defined(LEE_STDIO_FILES)
/* Well-formed lead and continuation bytes (as Rust's `from_utf8`, but
   without its checks for overlong forms and surrogates). */
static int utf8_ok(const unsigned char *s, size_t n) {
    size_t i = 0;
    while (i < n) {
        unsigned c = s[i];
        size_t k = c < 0x80 ? 0 : (c & 0xE0) == 0xC0 ? 1 : (c & 0xF0) == 0xE0 ? 2
                 : (c & 0xF8) == 0xF0 ? 3 : 4;
        if (k == 4 || k > n - i - 1) return 0;
        for (size_t j = 1; j <= k; j++)
            if ((s[i + j] & 0xC0) != 0x80) return 0;
        i += k + 1;
    }
    return 1;
}

rv lee_IO_fsRead(rv path, rv w) {
    lee_dec(w);
    char *p = c_path(path);
    lee_dec(path);
#ifndef LEE_NO_FS
    struct stat st;
    if (stat(p, &st) == 0 && S_ISDIR(st.st_mode)) {
        free(p);
        io_fail(EISDIR, NULL);
        return mk_str("", 0);
    }
#endif
    FILE *f = fopen(p, "rb");
    free(p);
    if (!f) {
        io_fail(errno, NULL);
        return mk_str("", 0);
    }
    size_t cap = 4096, len = 0, n;
    char *buf = xmalloc(cap);
    while ((n = fread(buf + len, 1, cap - len, f)) > 0) {
        len += n;
        if (len == cap) buf = xrealloc(buf, cap *= 2);
    }
    int bad = ferror(f) ? errno : 0;
    fclose(f);
    if (bad || !utf8_ok((unsigned char *)buf, len)) {
        free(buf);
        io_fail(bad ? bad : EILSEQ, bad ? NULL : "not UTF-8 text");
        return mk_str("", 0);
    }
    io_ok();
    rv r = mk_str(buf, len);
    free(buf);
    return r;
}

rv lee_IO_fsReadBytes(rv path, rv w) {
    lee_dec(w);
    char *p = c_path(path);
    lee_dec(path);
    FILE *f = fopen(p, "rb");
    free(p);
    arr_t *a = mk_arr(4096);
    if (!f) {
        io_fail(errno, NULL);
        return (rv)a;
    }
    unsigned char buf[65536];
    size_t n;
    while ((n = fread(buf, 1, sizeof buf, f)) > 0) {
        if (a->size + n > a->cap) {
            while (a->size + n > a->cap) a->cap *= 2;
            a->a = xrealloc(a->a, a->cap * sizeof(rv));
        }
        for (size_t i = 0; i < n; i++) a->a[a->size++] = LEE_NAT(buf[i]);
    }
    int bad = ferror(f) ? errno : 0;
    fclose(f);
    if (bad) io_fail(bad, NULL); else io_ok();
    return (rv)a;
}

rv lee_IO_fsReadRange(rv path, rv off, rv len, rv w) {
    lee_dec(w);
    char *p = c_path(path);
    lee_dec(path);
    /* A bound past any file is as good as "to the end". */
    uint64_t o = LEE_IS_SMALL(off) ? (uint64_t)((off) >> 2) : UINT64_MAX;
    uint64_t n = LEE_IS_SMALL(len) ? (uint64_t)((len) >> 2) : UINT64_MAX;
    lee_dec(off);
    lee_dec(len);
    FILE *f = fopen(p, "rb");
    free(p);
    arr_t *a = mk_arr(n < 65536 ? (size_t)n + 1 : 65536);
    if (!f) {
        io_fail(errno, NULL);
        return (rv)a;
    }
    if (o != 0 && fseek(f, (long)(o > (uint64_t)LONG_MAX ? LONG_MAX : o), SEEK_SET) != 0) {
        fclose(f);
        io_ok();
        return (rv)a;
    }
    unsigned char buf[65536];
    while (n > 0) {
        size_t want = n < sizeof buf ? (size_t)n : sizeof buf;
        size_t got = fread(buf, 1, want, f);
        if (got == 0) break;
        if (a->size + got > a->cap) {
            while (a->size + got > a->cap) a->cap *= 2;
            a->a = xrealloc(a->a, a->cap * sizeof(rv));
        }
        for (size_t i = 0; i < got; i++) a->a[a->size++] = LEE_NAT(buf[i]);
        n -= got;
    }
    int bad = ferror(f) ? errno : 0;
    fclose(f);
    if (bad) io_fail(bad, NULL); else io_ok();
    return (rv)a;
}

rv lee_IO_fsWriteBytes(rv path, rv b, rv w) {
    lee_dec(w);
    char *p = c_path(path);
    lee_dec(path);
    arr_t *a = as_arr(b);
    FILE *f = fopen(p, "wb");
    free(p);
    if (!f) {
        io_fail(errno, NULL);
        lee_dec(b);
        return LEE_UNIT;
    }
    unsigned char buf[65536];
    size_t k = 0;
    int bad = 0;
    for (size_t i = 0; i < a->size && !bad; i++) {
        buf[k++] = (unsigned char)(a->a[i] >> 2);
        if (k == sizeof buf) { if (fwrite(buf, 1, k, f) != k) bad = errno; k = 0; }
    }
    if (!bad && k && fwrite(buf, 1, k, f) != k) bad = errno;
    if (fclose(f) != 0 && !bad) bad = errno;
    lee_dec(b);
    if (bad) io_fail(bad, NULL); else io_ok();
    return LEE_UNIT;
}

static rv fs_put(rv path, rv s, rv w, const char *mode) {
    lee_dec(w);
    char *p = c_path(path);
    lee_dec(path);
    str_t *t = as_str(s);
    FILE *f = fopen(p, mode);
    free(p);
    if (!f) {
        io_fail(errno, NULL);
    } else if (fwrite(t->s, 1, t->len, f) != t->len) {
        io_fail(errno, NULL);
        fclose(f);
    } else if (fclose(f) != 0) {
        io_fail(errno, NULL);
    } else {
        io_ok();
    }
    lee_dec(s);
    return LEE_UNIT;
}

rv lee_IO_fsWrite(rv path, rv s, rv w) { return fs_put(path, s, w, "wb"); }
rv lee_IO_fsAppend(rv path, rv s, rv w) { return fs_put(path, s, w, "ab"); }

#endif

#ifndef LEE_NO_FS
/* A call on a path: 0 on success, as unlink and the others. */
static rv fs_call(rv path, rv w, int (*f)(const char *)) {
    lee_dec(w);
    char *p = c_path(path);
    lee_dec(path);
    if (f(p) == 0) io_ok(); else io_fail(errno, NULL);
    free(p);
    return LEE_UNIT;
}

static int mkdir_one(const char *p) { return mkdir(p, 0777); }

rv lee_IO_fsRemoveFile(rv path, rv w) { return fs_call(path, w, unlink); }
rv lee_IO_fsRemoveDir(rv path, rv w) { return fs_call(path, w, rmdir); }
rv lee_IO_fsCreateDir(rv path, rv w) { return fs_call(path, w, mkdir_one); }

static int cmp_str(const void *a, const void *b) {
    return strcmp(*(char *const *)a, *(char *const *)b);
}

rv lee_IO_fsReadDir(rv path, rv w) {
    lee_dec(w);
    char *p = c_path(path);
    lee_dec(path);
    DIR *d = opendir(p);
    free(p);
    if (!d) {
        io_fail(errno, NULL);
        return NIL;
    }
    size_t n = 0, cap = 16;
    char **names = xmalloc(cap * sizeof *names);
    struct dirent *e;
    while ((e = readdir(d))) {
        if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
        if (n == cap) names = xrealloc(names, (cap *= 2) * sizeof *names);
        names[n++] = strdup(e->d_name);
    }
    closedir(d);
    qsort(names, n, sizeof *names, cmp_str);
    rv l = NIL;
    for (size_t i = n; i-- > 0;) {
        l = CONS(mk_str(names[i], strlen(names[i])), l);
        free(names[i]);
    }
    free(names);
    io_ok();
    return l;
}

rv lee_IO_fsRename(rv src, rv dst, rv w) {
    lee_dec(w);
    char *a = c_path(src), *b = c_path(dst);
    lee_dec(src);
    lee_dec(dst);
    if (rename(a, b) == 0) io_ok(); else io_fail(errno, NULL);
    free(a);
    free(b);
    return LEE_UNIT;
}

rv lee_IO_fsKind(rv path, rv w) {
    lee_dec(w);
    char *p = c_path(path);
    lee_dec(path);
    struct stat st;
    uint64_t k = stat(p, &st) != 0 ? 0 : S_ISREG(st.st_mode) ? 1 : S_ISDIR(st.st_mode) ? 2 : 3;
    if (lstat(p, &st) == 0 && S_ISLNK(st.st_mode)) k += 8;
    free(p);
    return LEE_NAT(k);
}

#else
static rv fs_none(rv w) {
    lee_dec(w);
    io_fail(ENOSYS, "no file system");
    return LEE_UNIT;
}
#ifndef LEE_STDIO_FILES
rv lee_IO_fsRead(rv path, rv w) { lee_dec(path); fs_none(w); return mk_str("", 0); }
rv lee_IO_fsReadBytes(rv path, rv w) { lee_dec(path); fs_none(w); return (rv)mk_arr(0); }
rv lee_IO_fsReadRange(rv path, rv off, rv len, rv w) { lee_dec(path); lee_dec(off); lee_dec(len); fs_none(w); return (rv)mk_arr(0); }
rv lee_IO_fsWriteBytes(rv path, rv b, rv w) { lee_dec(path); lee_dec(b); fs_none(w); return LEE_UNIT; }
rv lee_IO_fsWrite(rv path, rv s, rv w) { lee_dec(path); lee_dec(s); return fs_none(w); }
rv lee_IO_fsAppend(rv path, rv s, rv w) { lee_dec(path); lee_dec(s); return fs_none(w); }
#endif
rv lee_IO_fsRemoveFile(rv path, rv w) { lee_dec(path); return fs_none(w); }
rv lee_IO_fsRemoveDir(rv path, rv w) { lee_dec(path); return fs_none(w); }
rv lee_IO_fsCreateDir(rv path, rv w) { lee_dec(path); return fs_none(w); }
rv lee_IO_fsReadDir(rv path, rv w) { lee_dec(path); fs_none(w); return NIL; }
rv lee_IO_fsRename(rv src, rv dst, rv w) { lee_dec(src); lee_dec(dst); return fs_none(w); }
rv lee_IO_fsKind(rv path, rv w) { lee_dec(path); lee_dec(w); return LEE_NAT(0); }
#endif

/* `IO.Ref α` (lib/core/IO.lee): a one-field constructor whose field is
   replaced in place. Compiled code never looks inside it (`IO.Ref` is an
   opaque definition), so only these primitives touch the field. */
rv lee_IO_refNew(rv ty, rv a, rv w) {
    lee_dec(ty);
    lee_dec(w);
    rv r = mk_ctor(0, 1);
    ((ctor_t *)r)->f[0] = a;
    return r;
}

rv lee_IO_refGet(rv ty, rv r, rv w) {
    lee_dec(ty);
    lee_dec(w);
    rv v = ((ctor_t *)r)->f[0];
    lee_inc(v);
    lee_dec(r);
    return v;
}

rv lee_IO_refSet(rv ty, rv r, rv v, rv w) {
    lee_dec(ty);
    lee_dec(w);
    rv old = ((ctor_t *)r)->f[0];
    ((ctor_t *)r)->f[0] = v;
    lee_dec(old);
    lee_dec(r);
    return LEE_UNIT;
}

/* Sockets (lib/core/IO.lee `IO.net*`): a handle is the file descriptor. */
static uint64_t low64(rv v);
static char g_peer[64];

#ifndef LEE_NO_FS
static void peer_text(const struct sockaddr *sa) {
    char ip[INET6_ADDRSTRLEN] = "";
    unsigned port = 0;
    if (sa->sa_family == AF_INET) {
        const struct sockaddr_in *a = (const struct sockaddr_in *)sa;
        inet_ntop(AF_INET, &a->sin_addr, ip, sizeof ip);
        port = ntohs(a->sin_port);
        snprintf(g_peer, sizeof g_peer, "%s:%u", ip, port);
    } else if (sa->sa_family == AF_INET6) {
        const struct sockaddr_in6 *a = (const struct sockaddr_in6 *)sa;
        inet_ntop(AF_INET6, &a->sin6_addr, ip, sizeof ip);
        port = ntohs(a->sin6_port);
        snprintf(g_peer, sizeof g_peer, "[%s]:%u", ip, port);
    }
}

/* The first address of `host`:`port` (`kind` SOCK_STREAM or SOCK_DGRAM). */
static struct addrinfo *net_addr(rv host, rv port, int kind, int passive) {
    char *h = c_path(host);
    lee_dec(host);
    uint64_t pn = low64(port);
    char ps[16];
    snprintf(ps, sizeof ps, "%u", (unsigned)(pn & 0xffff));
    struct addrinfo hints, *res = NULL;
    memset(&hints, 0, sizeof hints);
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = kind;
    if (passive) hints.ai_flags = AI_PASSIVE;
    int e = getaddrinfo(h, ps, &hints, &res);
    free(h);
    if (e != 0) {
        io_fail(0, gai_strerror(e));
        return NULL;
    }
    return res;
}

static rv net_open(rv host, rv port, rv w, int kind, int listen_) {
    lee_dec(w);
    signal(SIGPIPE, SIG_IGN);
    struct addrinfo *res = net_addr(host, port, kind, listen_ || kind == SOCK_DGRAM);
    if (!res) return LEE_NAT(0);
    if (kind == SOCK_STREAM && !listen_) {
        /* Every address of the host in turn (`localhost` may resolve to ::1
           first while the server is on 127.0.0.1). */
        int e = ECONNREFUSED;
        for (struct addrinfo *r = res; r; r = r->ai_next) {
            int fd = socket(r->ai_family, r->ai_socktype, r->ai_protocol);
            if (fd < 0) { e = errno; continue; }
            if (connect(fd, r->ai_addr, r->ai_addrlen) == 0) {
                freeaddrinfo(res);
                io_ok();
                return LEE_NAT((uint64_t)fd);
            }
            e = errno;
            close(fd);
        }
        freeaddrinfo(res);
        io_fail(e, NULL);
        return LEE_NAT(0);
    }
    int fd = socket(res->ai_family, res->ai_socktype, res->ai_protocol);
    if (fd < 0) {
        io_fail(errno, NULL);
        freeaddrinfo(res);
        return LEE_NAT(0);
    }
    int ok;
    if (kind == SOCK_STREAM && !listen_) {
        ok = connect(fd, res->ai_addr, res->ai_addrlen) == 0;
    } else {
        int one = 1;
        if (kind == SOCK_STREAM) setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
        ok = bind(fd, res->ai_addr, res->ai_addrlen) == 0 &&
             (kind != SOCK_STREAM || listen(fd, 128) == 0);
    }
    int e = errno;
    freeaddrinfo(res);
    if (!ok) {
        close(fd);
        io_fail(e, NULL);
        return LEE_NAT(0);
    }
    io_ok();
    return LEE_NAT((uint64_t)fd);
}

rv lee_IO_netConnect(rv host, rv port, rv w) { return net_open(host, port, w, SOCK_STREAM, 0); }
rv lee_IO_netListen(rv host, rv port, rv w) { return net_open(host, port, w, SOCK_STREAM, 1); }
rv lee_IO_udpBind(rv host, rv port, rv w) { return net_open(host, port, w, SOCK_DGRAM, 0); }

rv lee_IO_netAccept(rv sock, rv w) {
    lee_dec(w);
    int fd = (int)low64(sock);
    struct sockaddr_storage sa;
    socklen_t n = sizeof sa;
    int c;
    do c = accept(fd, (struct sockaddr *)&sa, &n); while (c < 0 && errno == EINTR);
    if (c < 0) {
        io_fail(errno, NULL);
        return LEE_NAT(0);
    }
    peer_text((struct sockaddr *)&sa);
    io_ok();
    return LEE_NAT((uint64_t)c);
}

static unsigned char *bytes_of(rv b, size_t *len) {
    arr_t *a = as_arr(b);
    unsigned char *buf = xmalloc(a->size + 1);
    for (size_t i = 0; i < a->size; i++) buf[i] = (unsigned char)(a->a[i] >> 2);
    *len = a->size;
    lee_dec(b);
    return buf;
}

rv lee_IO_netSend(rv sock, rv b, rv w) {
    lee_dec(w);
    int fd = (int)low64(sock);
    size_t len;
    unsigned char *buf = bytes_of(b, &len);
    size_t done = 0;
    while (done < len) {
        ssize_t k = send(fd, buf + done, len - done, 0);
        if (k < 0) {
            if (errno == EINTR) continue;
            io_fail(errno, NULL);
            free(buf);
            return LEE_NAT(done);
        }
        done += (size_t)k;
    }
    free(buf);
    io_ok();
    return LEE_NAT(done);
}

rv lee_IO_udpSendTo(rv sock, rv host, rv port, rv b, rv w) {
    int fd = (int)low64(sock);
    size_t len;
    unsigned char *buf = bytes_of(b, &len);
    lee_dec(w);
    struct addrinfo *res = net_addr(host, port, SOCK_DGRAM, 0);
    if (!res) {
        free(buf);
        return LEE_NAT(0);
    }
    ssize_t k = sendto(fd, buf, len, 0, res->ai_addr, res->ai_addrlen);
    int e = errno;
    freeaddrinfo(res);
    free(buf);
    if (k < 0) {
        io_fail(e, NULL);
        return LEE_NAT(0);
    }
    io_ok();
    return LEE_NAT((uint64_t)k);
}

static rv net_recv(rv sock, rv max, int udp) {
    int fd = (int)low64(sock);
    uint64_t m = low64(max);
    if (m < 1) m = 1;
    if (m > (1u << 20)) m = 1u << 20;
    unsigned char *buf = xmalloc(m);
    ssize_t k;
    struct sockaddr_storage sa;
    socklen_t n = sizeof sa;
    do k = udp ? recvfrom(fd, buf, m, 0, (struct sockaddr *)&sa, &n) : recv(fd, buf, m, 0);
    while (k < 0 && errno == EINTR);
    arr_t *a = mk_arr(k > 0 ? (size_t)k : 1);
    if (k < 0) {
        io_fail(errno, NULL);
    } else {
        for (ssize_t i = 0; i < k; i++) a->a[a->size++] = LEE_NAT(buf[i]);
        if (udp) peer_text((struct sockaddr *)&sa);
        io_ok();
    }
    free(buf);
    return (rv)a;
}

rv lee_IO_netRecv(rv sock, rv max, rv w) { lee_dec(w); return net_recv(sock, max, 0); }
rv lee_IO_udpRecvFrom(rv sock, rv max, rv w) { lee_dec(w); return net_recv(sock, max, 1); }

rv lee_IO_netClose(rv sock, rv w) {
    lee_dec(w);
    int fd = (int)low64(sock);
    shutdown(fd, SHUT_RDWR);
    close(fd);
    io_ok();
    return LEE_UNIT;
}

rv lee_IO_netLocalPort(rv sock, rv w) {
    lee_dec(w);
    int fd = (int)low64(sock);
    struct sockaddr_storage sa;
    socklen_t n = sizeof sa;
    if (getsockname(fd, (struct sockaddr *)&sa, &n) != 0) {
        io_fail(errno, NULL);
        return LEE_NAT(0);
    }
    io_ok();
    if (sa.ss_family == AF_INET) return LEE_NAT(ntohs(((struct sockaddr_in *)&sa)->sin_port));
    return LEE_NAT(ntohs(((struct sockaddr_in6 *)&sa)->sin6_port));
}

rv lee_IO_netPoll(rv sock, rv ms, rv w) {
    lee_dec(w);
    struct pollfd p = {(int)low64(sock), POLLIN, 0};
    uint64_t m = low64(ms);
    int k;
    do k = poll(&p, 1, m > 2147483647u ? 2147483647 : (int)m);
    while (k < 0 && errno == EINTR);
    io_ok();
    return LEE_TAG(k > 0 ? 1 : 0);
}

rv lee_IO_dnsResolve(rv host, rv w) {
    lee_dec(w);
    char *h = c_path(host);
    lee_dec(host);
    struct addrinfo hints, *res = NULL;
    memset(&hints, 0, sizeof hints);
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    int e = getaddrinfo(h, NULL, &hints, &res);
    free(h);
    if (e != 0) {
        io_fail(0, gai_strerror(e));
        return NIL;
    }
    char seen[32][INET6_ADDRSTRLEN];
    int ns = 0;
    for (struct addrinfo *r = res; r && ns < 32; r = r->ai_next) {
        char ip[INET6_ADDRSTRLEN] = "";
        if (r->ai_family == AF_INET)
            inet_ntop(AF_INET, &((struct sockaddr_in *)r->ai_addr)->sin_addr, ip, sizeof ip);
        else if (r->ai_family == AF_INET6)
            inet_ntop(AF_INET6, &((struct sockaddr_in6 *)r->ai_addr)->sin6_addr, ip, sizeof ip);
        else continue;
        int dup = 0;
        for (int i = 0; i < ns; i++) dup |= strcmp(seen[i], ip) == 0;
        if (!dup) strcpy(seen[ns++], ip);
    }
    freeaddrinfo(res);
    rv l = NIL;
    for (int i = ns; i-- > 0;) l = CONS(mk_str(seen[i], strlen(seen[i])), l);
    io_ok();
    return l;
}
#else
static rv net_none(rv w) {
    lee_dec(w);
    io_fail(ENOSYS, "no network");
    return LEE_NAT(0);
}
rv lee_IO_netConnect(rv h, rv p, rv w) { lee_dec(h); lee_dec(p); return net_none(w); }
rv lee_IO_netListen(rv h, rv p, rv w) { lee_dec(h); lee_dec(p); return net_none(w); }
rv lee_IO_udpBind(rv h, rv p, rv w) { lee_dec(h); lee_dec(p); return net_none(w); }
rv lee_IO_netAccept(rv s, rv w) { lee_dec(s); return net_none(w); }
rv lee_IO_netSend(rv s, rv b, rv w) { lee_dec(s); lee_dec(b); return net_none(w); }
rv lee_IO_udpSendTo(rv s, rv h, rv p, rv b, rv w) { lee_dec(s); lee_dec(h); lee_dec(p); lee_dec(b); return net_none(w); }
rv lee_IO_netRecv(rv s, rv m, rv w) { lee_dec(s); lee_dec(m); net_none(w); return (rv)mk_arr(1); }
rv lee_IO_udpRecvFrom(rv s, rv m, rv w) { lee_dec(s); lee_dec(m); net_none(w); return (rv)mk_arr(1); }
rv lee_IO_netClose(rv s, rv w) { lee_dec(s); net_none(w); return LEE_UNIT; }
rv lee_IO_netLocalPort(rv s, rv w) { lee_dec(s); return net_none(w); }
rv lee_IO_dnsResolve(rv h, rv w) { lee_dec(h); net_none(w); return NIL; }
rv lee_IO_netPoll(rv s, rv m, rv w) { lee_dec(s); lee_dec(m); net_none(w); return LEE_TAG(0); }
#endif

/* TLS runs in the VM (`lee run`, rustls); native programs do not have it yet. */
static rv tls_none(rv w) {
    lee_dec(w);
    io_fail(ENOSYS, "TLS is available under `lee run` only");
    return LEE_NAT(0);
}
rv lee_IO_tlsConnect(rv h, rv p, rv c, rv w) { lee_dec(h); lee_dec(p); lee_dec(c); return tls_none(w); }
rv lee_IO_tlsListen(rv h, rv p, rv c, rv k, rv w) { lee_dec(h); lee_dec(p); lee_dec(c); lee_dec(k); return tls_none(w); }

rv lee_IO_netPeer(rv w) {
    lee_dec(w);
    return mk_str(g_peer, strlen(g_peer));
}

/* `Float`: IEEE-754 doubles kept as their bits in a Nat (lib/core/Float.lee),
   with every NaN the same so that native programs agree with the VM. */
static uint64_t f_bits(rv v) {
    uint64_t x;
    if (to_u64(v, &x)) { lee_dec(v); return x; }
    big_t *b = (big_t *)v;
    x = b->d[0] | (b->len > 1 ? (uint64_t)b->d[1] << 32 : 0);
    lee_dec(v);
    return x;
}

static double f_of(rv v) { uint64_t x = f_bits(v); double d; memcpy(&d, &x, 8); return d; }

static rv f_ret(double d) {
    uint64_t x;
    if (isnan(d)) x = 0x7ff8000000000000ull; else memcpy(&x, &d, 8);
    return lee_ffi_ret(x);
}

/* For typed code (compiler/back/Back.lee): a Float value as a double
   (consuming it) and back, and the operations on doubles. */
double lee_f_of(rv v) { return f_of(v); }
rv lee_f_box(double d) { return f_ret(d); }

/* ---------------------------------------------------------------------------
 * Float arrays: doubles without a box, updated in place when unshared. */

static farr_t *mk_farr(size_t cap) {
    farr_t *a = alloc_obj(sizeof(farr_t), LEE_FARR, 0);
    a->size = 0;
    a->cap = cap;
    a->a = xmalloc((cap ? cap : 1) * sizeof(double));
    return a;
}

static farr_t *as_farr(rv v) {
    if (!LEE_IS_PTR(v) || KIND(v) != LEE_FARR) lee_panic("runtime error: expected a float array");
    return (farr_t *)v;
}

static farr_t *farr_unique(rv v) {
    farr_t *a = as_farr(v);
    if (a->h.rc == 1) return a;
    farr_t *c = mk_farr(a->size);
    memcpy(c->a, a->a, a->size * sizeof(double));
    c->size = a->size;
    lee_dec(v);
    return c;
}

rv lee_FloatArray_ofArray(rv v) {
    arr_t *x = as_arr(v);
    farr_t *a = mk_farr(x->size);
    for (size_t i = 0; i < x->size; i++) {
        lee_inc(x->a[i]);
        a->a[i] = f_of(x->a[i]);
    }
    a->size = x->size;
    lee_dec(v);
    return (rv)a;
}

rv lee_FloatArray_toArray(rv v) {
    farr_t *a = as_farr(v);
    arr_t *x = mk_arr(a->size);
    for (size_t i = 0; i < a->size; i++) x->a[i] = f_ret(a->a[i]);
    x->size = a->size;
    lee_dec(v);
    return (rv)x;
}

rv lee_FloatArray_size(rv v) {
    size_t n = as_farr(v)->size;
    lee_dec(v);
    return LEE_NAT(n);
}

double lee_FloatArray_get_d_slow(rv v, rv i) {
    farr_t *a = as_farr(v);
    size_t k = to_index(i);
    if (k >= a->size) lee_panic("FloatArray.get!: index out of bounds");
    double d = a->a[k];
    lee_dec(v);
    lee_dec(i);
    return d;
}

rv lee_FloatArray_get_x(rv v, rv i) { return f_ret(lee_FloatArray_get_d_slow(v, i)); }

rv lee_FloatArray_set_d_slow(rv v, rv i, double d) {
    size_t k = to_index(i);
    lee_dec(i);
    if (k >= as_farr(v)->size) return v;
    farr_t *a = farr_unique(v);
    a->a[k] = d;
    return (rv)a;
}

rv lee_FloatArray_set_x(rv v, rv i, rv d) { return lee_FloatArray_set_d_slow(v, i, f_of(d)); }

rv lee_FloatArray_push_d(rv v, double d) {
    farr_t *a = farr_unique(v);
    if (a->size == a->cap) a->a = xrealloc(a->a, (a->cap = a->cap * 2 + 4) * sizeof(double));
    a->a[a->size++] = d;
    return (rv)a;
}

rv lee_FloatArray_push(rv v, rv d) { return lee_FloatArray_push_d(v, f_of(d)); }

rv lee_FloatArray_pop(rv v) {
    farr_t *a = farr_unique(v);
    if (a->size > 0) a->size--;
    return (rv)a;
}

/* For C code (`@[extern_c]`): the doubles of a float array, valid while
   the array is alive and not updated. */
double *lee_FloatArray_data(rv v) { return as_farr(v)->a; }

static rv f_of_sci(rv m, rv e, int neg) {
    /* Clinger's fast path: m and 10^e exact in a double, one rounding. */
    uint64_t mu, eu;
    if (LEE_IS_SMALL(m) && LEE_IS_SMALL(e)) {
        mu = m >> 2;
        eu = e >> 2;
        if (mu < (1ull << 53) && eu <= 22) {
            static const double p10[] = {1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11,
                                         1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22};
            return f_ret(neg ? (double)mu / p10[eu] : (double)mu * p10[eu]);
        }
    }
    rv ms = lee_Nat_repr(m);
    uint64_t x;
    if (!to_u64(e, &x) || x > 1000000) x = 1000000;
    lee_dec(e);
    str_t *s = as_str(ms);
    char *buf = xmalloc(s->len + 32);
    memcpy(buf, s->s, s->len);
    snprintf(buf + s->len, 32, "e%s%llu", neg ? "-" : "", (unsigned long long)x);
    lee_dec(ms);
    double d = strtod(buf, NULL);
    free(buf);
    return f_ret(d);
}

rv lee_Float_ofSciPos(rv m, rv e) { return f_of_sci(m, e, 0); }
double lee_f_sci_d(rv m, rv e, int neg) {
    /* The same fast path as f_of_sci, without boxing the result. */
    if (LEE_IS_SMALL(m) && LEE_IS_SMALL(e)) {
        uint64_t mu = m >> 2, eu = e >> 2;
        if (mu < (1ull << 53) && eu <= 22) {
            static const double p10[] = {1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11,
                                         1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22};
            return neg ? (double)mu / p10[eu] : (double)mu * p10[eu];
        }
    }
    return f_of(f_of_sci(m, e, neg));
}
rv lee_Float_ofSciNeg(rv m, rv e) { return f_of_sci(m, e, 1); }

rv lee_Float_un(rv op, rv a) {
    uint64_t o = lee_ffi_arg(op);
    return f_ret(lee_f_un_d(o, f_of(a)));
}

double lee_f_un_d(uint64_t o, double x) {
    double r;
    switch (o) {
    case 0: r = -x; break;
    case 1: r = fabs(x); break;
    case 2: r = sqrt(x); break;
    case 3: r = exp(x); break;
    case 4: r = log(x); break;
    case 5: r = sin(x); break;
    case 6: r = cos(x); break;
    case 7: r = tan(x); break;
    case 8: r = asin(x); break;
    case 9: r = acos(x); break;
    case 10: r = atan(x); break;
    case 11: r = floor(x); break;
    case 12: r = ceil(x); break;
    case 13: r = round(x); break;
    case 14: r = trunc(x); break;
    case 15: r = sinh(x); break;
    case 16: r = cosh(x); break;
    case 17: r = tanh(x); break;
    case 18: r = log2(x); break;
    case 19: r = log10(x); break;
    case 20: r = exp2(x); break;
    case 21: r = cbrt(x); break;
    default: r = NAN;
    }
    return r;
}

rv lee_Float_bin(rv op, rv a, rv b) {
    uint64_t o = lee_ffi_arg(op);
    double x = f_of(a), y = f_of(b);
    if (o >= 6 && o <= 8) return LEE_NAT(lee_f_cmp(o, x, y));
    return f_ret(lee_f_bin_d(o, x, y));
}

double lee_f_bin_d(uint64_t o, double x, double y) {
    switch (o) {
    case 0: return x + y;
    case 1: return x - y;
    case 2: return x * y;
    case 3: return x / y;
    case 4: return pow(x, y);
    case 5: return atan2(x, y);
    case 9: return fmin(x, y);
    case 10: return fmax(x, y);
    case 11: return fmod(x, y);
    default: return NAN;
    }
}

/* The shortest d.ddde±x that reads back as the number, written as Rust
   writes it (`1.5e-7`, `1e21`), so that the VM and native programs agree. */
rv lee_Float_toSci(rv a) {
    double x = f_of(a);
    if (isnan(x)) return mk_str("NaN", 3);
    if (isinf(x)) return x > 0 ? mk_str("inf", 3) : mk_str("-inf", 4);
    char buf[64];
    int p = 0;
    for (; p < 17; p++) {
        snprintf(buf, sizeof buf, "%.*e", p, x);
        if (strtod(buf, NULL) == x) break;
    }
    if (p == 17) snprintf(buf, sizeof buf, "%.16e", x);
    char *e = strchr(buf, 'e');
    int ex = atoi(e + 1);
    int n = snprintf(e, sizeof buf - (size_t)(e - buf), "e%d", ex);
    return mk_str(buf, (size_t)(e - buf) + (size_t)n);
}

/* The environment, the clock and child processes. */
static uint64_t g_proc_status;
static char *g_proc_err;
static size_t g_proc_err_len;

rv lee_IO_procStatus(rv w) { lee_dec(w); return lee_ffi_ret(g_proc_status); }
rv lee_IO_procStderr(rv w) {
    lee_dec(w);
    return mk_str(g_proc_err ? g_proc_err : "", g_proc_err_len);
}

#ifndef LEE_NO_FS
rv lee_IO_envGet(rv name, rv w) {
    lee_dec(w);
    char *n = c_path(name);
    lee_dec(name);
    const char *v = getenv(n);
    free(n);
    if (!v) {
        g_io_code = 1;
        snprintf(g_io_msg, sizeof g_io_msg, "not set");
        return mk_str("", 0);
    }
    io_ok();
    return mk_str(v, strlen(v));
}

rv lee_IO_currentDir(rv w) {
    lee_dec(w);
    char buf[4096];
    if (!getcwd(buf, sizeof buf)) return mk_str("", 0);
    return mk_str(buf, strlen(buf));
}

static uint64_t g_mono_start;

static uint64_t clock_ns(clockid_t id) {
    struct timespec t;
    if (clock_gettime(id, &t) != 0) return 0;
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

rv lee_IO_monoNanos(rv w) {
    lee_dec(w);
    uint64_t t = clock_ns(CLOCK_MONOTONIC);
    if (!g_mono_start) g_mono_start = t ? t : 1;
    return lee_ffi_ret(t - g_mono_start);
}

rv lee_IO_unixNanos(rv w) { lee_dec(w); return lee_ffi_ret(clock_ns(CLOCK_REALTIME)); }

rv lee_IO_sleep(rv ms, rv w) {
    lee_dec(w);
    uint64_t m = lee_ffi_arg(ms);
    fflush(stdout);
    struct timespec t = {(time_t)(m / 1000), (long)(m % 1000) * 1000000L};
    while (nanosleep(&t, &t) != 0 && errno == EINTR) {}
    return LEE_UNIT;
}

/* Appends what is readable on `fd` to the buffer; 0 at the end. */
static int drain(int fd, char **buf, size_t *len, size_t *cap) {
    if (*len + 4096 > *cap) *buf = xrealloc(*buf, *cap = 2 * *cap + 4096);
    ssize_t n = read(fd, *buf + *len, *cap - *len);
    if (n > 0) { *len += (size_t)n; return 1; }
    if (n < 0 && errno == EINTR) return 1;
    return 0;
}

rv lee_IO_procRun(rv cmd, rv args, rv input, rv cwd, rv env, rv timeout, rv inherit, rv w) {
    lee_dec(w);
    uint64_t tmo = lee_ffi_arg(timeout);
    int inh = lee_ffi_arg(inherit) == 1;
    size_t envc = 0;
    for (rv p = env; LEE_IS_PTR(p); p = ((ctor_t *)p)->f[1]) envc++;
    char **envv = xmalloc((envc + 1) * sizeof *envv);
    envc = 0;
    for (rv p = env; LEE_IS_PTR(p); p = ((ctor_t *)p)->f[1]) envv[envc++] = c_path(((ctor_t *)p)->f[0]);
    lee_dec(env);
    size_t argc = 1;
    for (rv p = args; LEE_IS_PTR(p); p = ((ctor_t *)p)->f[1]) argc++;
    char **argv = xmalloc((argc + 1) * sizeof *argv);
    argv[0] = c_path(cmd);
    size_t i = 1;
    for (rv p = args; LEE_IS_PTR(p); p = ((ctor_t *)p)->f[1]) argv[i++] = c_path(((ctor_t *)p)->f[0]);
    argv[argc] = NULL;
    char *dir = c_path(cwd);
    lee_dec(cmd);
    lee_dec(args);
    lee_dec(cwd);
    int pin[2], pout[2], perr[2], pexec[2];
    fflush(stdout);
    fflush(stderr);
    int ok = pipe(pin) == 0 && pipe(pout) == 0 && pipe(perr) == 0 && pipe(pexec) == 0;
    pid_t pid = ok ? fork() : -1;
    if (pid == 0) {
        /* With a timeout, its own process group, so that the kill reaches
           what it starts too. */
        if (tmo) setpgid(0, 0);
        dup2(pin[0], 0);
        if (!inh) {
            dup2(pout[1], 1);
            dup2(perr[1], 2);
        }
        for (size_t k = 0; k < envc; k++) {
            char *eq = strchr(envv[k], '=');
            if (eq) { *eq = 0; setenv(envv[k], eq + 1, 1); }
            else unsetenv(envv[k]);
        }
        close(pin[0]); close(pin[1]); close(pout[0]); close(pout[1]);
        close(perr[0]); close(perr[1]); close(pexec[0]);
        fcntl(pexec[1], F_SETFD, FD_CLOEXEC);
        int e = 0;
        if (dir[0] && chdir(dir) != 0) e = errno;
        else { execvp(argv[0], argv); e = errno; }
        /* Tell the parent why it did not start. */
        ssize_t r = write(pexec[1], &e, sizeof e);
        (void)r;
        _exit(127);
    }
    for (size_t k = 0; k < argc; k++) free(argv[k]);
    free(argv);
    for (size_t k = 0; k < envc; k++) free(envv[k]);
    free(envv);
    free(dir);
    if (pid < 0) {
        io_fail(errno, NULL);
        lee_dec(input);
        g_proc_status = 127;
        g_proc_err_len = 0;
        return mk_str("", 0);
    }
    if (tmo) setpgid(pid, pid);
    close(pin[0]); close(pout[1]); close(perr[1]); close(pexec[1]);
    /* Non-blocking: a write of the whole input to a full pipe would wait
       while the child waits for its output to be read. */
    fcntl(pin[1], F_SETFL, fcntl(pin[1], F_GETFL) | O_NONBLOCK);
    int e = 0;
    ssize_t got = read(pexec[0], &e, sizeof e);
    close(pexec[0]);
    if (got == (ssize_t)sizeof e) {
        close(pin[1]); close(pout[0]); close(perr[0]);
        waitpid(pid, NULL, 0);
        io_fail(e, NULL);
        lee_dec(input);
        g_proc_status = 127;
        g_proc_err_len = 0;
        return mk_str("", 0);
    }
    /* Feed standard input and read both outputs, without blocking on any. */
    void (*old)(int) = signal(SIGPIPE, SIG_IGN);
    str_t *in = as_str(input);
    size_t off = 0, olen = 0, ocap = 0, elen = 0, ecap = 0;
    char *obuf = NULL, *ebuf = NULL;
    int fin = in->len ? pin[1] : (close(pin[1]), -1), fo = pout[0], fe = perr[0];
    if (inh) { close(fo); close(fe); fo = fe = -1; }
    uint64_t deadline = tmo ? clock_ns(CLOCK_MONOTONIC) + tmo * 1000000u : 0;
    int killed = 0;
    for (;;) {
        int wait_ms = -1;
        if (deadline && !killed) {
            uint64_t now = clock_ns(CLOCK_MONOTONIC);
            if (now >= deadline) {
                kill(-pid, SIGKILL);
                killed = 1;
                if (fin >= 0) { close(fin); fin = -1; }
            } else {
                wait_ms = (int)((deadline - now) / 1000000u) + 1;
            }
        }
        if (fin < 0 && fo < 0 && fe < 0) {
            /* Nothing to read: with a timeout, still wait for the end. */
            if (!deadline || killed) break;
            int st0;
            pid_t r = waitpid(pid, &st0, WNOHANG);
            if (r == pid) {
                g_proc_status = WIFEXITED(st0) ? (uint64_t)WEXITSTATUS(st0)
                              : WIFSIGNALED(st0) ? 128 + (uint64_t)WTERMSIG(st0) : 127;
                pid = 0;
                break;
            }
            struct timespec t = {0, 2000000};
            nanosleep(&t, NULL);
            continue;
        }
        struct pollfd fds[3] = {{fin, POLLOUT, 0}, {fo, POLLIN, 0}, {fe, POLLIN, 0}};
        int pr = poll(fds, 3, wait_ms);
        if (pr < 0) { if (errno == EINTR) continue; break; }
        if (pr == 0) continue;
        if (fin >= 0 && fds[0].revents) {
            ssize_t n = write(fin, in->s + off, in->len - off);
            if (n > 0) off += (size_t)n;
            if (n < 0 && errno != EINTR && errno != EAGAIN) off = in->len;
            if (off >= in->len) { close(fin); fin = -1; }
        }
        if (fo >= 0 && fds[1].revents && !drain(fo, &obuf, &olen, &ocap)) { close(fo); fo = -1; }
        if (fe >= 0 && fds[2].revents && !drain(fe, &ebuf, &elen, &ecap)) { close(fe); fe = -1; }
    }
    signal(SIGPIPE, old);
    lee_dec(input);
    if (fo >= 0) close(fo);
    if (fe >= 0) close(fe);
    if (fin >= 0) close(fin);
    if (pid > 0) {
        int st = 0;
        while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
        g_proc_status = WIFEXITED(st) ? (uint64_t)WEXITSTATUS(st)
                      : WIFSIGNALED(st) ? 128 + (uint64_t)WTERMSIG(st) : 127;
    }
    free(g_proc_err);
    g_proc_err = ebuf;
    g_proc_err_len = elen;
    io_ok();
    rv r = mk_str(obuf ? obuf : "", olen);
    free(obuf);
    return r;
}

/* Children the program talks to (`IO.procSpawn`, leeai #13): handle k is
   g_kids[k - 1]. */
typedef struct { pid_t pid; int in; FILE *out; } kid_t;
static kid_t *g_kids;
static size_t g_nkids;

static kid_t *kid_at(rv h) {
    uint64_t k = lee_ffi_arg(h);
    lee_dec(h);
    return k >= 1 && k <= g_nkids && g_kids[k - 1].pid > 0 ? &g_kids[k - 1] : NULL;
}

rv lee_IO_procSpawn(rv cmd, rv args, rv cwd, rv env, rv w) {
    lee_dec(w);
    size_t envc = 0;
    for (rv p = env; LEE_IS_PTR(p); p = ((ctor_t *)p)->f[1]) envc++;
    char **envv = xmalloc((envc + 1) * sizeof *envv);
    envc = 0;
    for (rv p = env; LEE_IS_PTR(p); p = ((ctor_t *)p)->f[1]) envv[envc++] = c_path(((ctor_t *)p)->f[0]);
    lee_dec(env);
    size_t argc = 1;
    for (rv p = args; LEE_IS_PTR(p); p = ((ctor_t *)p)->f[1]) argc++;
    char **argv = xmalloc((argc + 1) * sizeof *argv);
    argv[0] = c_path(cmd);
    size_t i = 1;
    for (rv p = args; LEE_IS_PTR(p); p = ((ctor_t *)p)->f[1]) argv[i++] = c_path(((ctor_t *)p)->f[0]);
    argv[argc] = NULL;
    char *dir = c_path(cwd);
    lee_dec(cmd);
    lee_dec(args);
    lee_dec(cwd);
    int pin[2], pout[2], pexec[2];
    fflush(stdout);
    fflush(stderr);
    int ok = pipe(pin) == 0 && pipe(pout) == 0 && pipe(pexec) == 0;
    pid_t pid = ok ? fork() : -1;
    if (pid == 0) {
        dup2(pin[0], 0);
        dup2(pout[1], 1);
        for (size_t k = 0; k < envc; k++) {
            char *eq = strchr(envv[k], '=');
            if (eq) { *eq = 0; setenv(envv[k], eq + 1, 1); }
            else unsetenv(envv[k]);
        }
        close(pin[0]); close(pin[1]); close(pout[0]); close(pout[1]); close(pexec[0]);
        fcntl(pexec[1], F_SETFD, FD_CLOEXEC);
        int e = 0;
        if (dir[0] && chdir(dir) != 0) e = errno;
        else { execvp(argv[0], argv); e = errno; }
        ssize_t r = write(pexec[1], &e, sizeof e);
        (void)r;
        _exit(127);
    }
    for (size_t k = 0; k < argc; k++) free(argv[k]);
    free(argv);
    for (size_t k = 0; k < envc; k++) free(envv[k]);
    free(envv);
    free(dir);
    if (pid < 0) {
        io_fail(errno, NULL);
        return LEE_NAT(0);
    }
    close(pin[0]); close(pout[1]); close(pexec[1]);
    int e = 0;
    ssize_t got = read(pexec[0], &e, sizeof e);
    close(pexec[0]);
    if (got == (ssize_t)sizeof e) {
        close(pin[1]); close(pout[0]);
        waitpid(pid, NULL, 0);
        io_fail(e, NULL);
        return LEE_NAT(0);
    }
    /* The child's end of its input must not leak into later children. */
    fcntl(pin[1], F_SETFD, FD_CLOEXEC);
    fcntl(pout[0], F_SETFD, FD_CLOEXEC);
    g_kids = xrealloc(g_kids, (g_nkids + 1) * sizeof *g_kids);
    g_kids[g_nkids] = (kid_t){pid, pin[1], fdopen(pout[0], "r")};
    g_nkids++;
    io_ok();
    return lee_ffi_ret(g_nkids);
}

rv lee_IO_procWrite(rv h, rv s, rv w) {
    lee_dec(w);
    kid_t *k = kid_at(h);
    str_t *t = as_str(s);
    if (!k || k->in < 0) {
        io_fail(EBADF, "no such child, or its input is closed");
    } else {
        void (*old)(int) = signal(SIGPIPE, SIG_IGN);
        size_t off = 0;
        int bad = 0;
        while (off < t->len) {
            ssize_t n = write(k->in, t->s + off, t->len - off);
            if (n > 0) off += (size_t)n;
            else if (n < 0 && errno == EINTR) continue;
            else { bad = errno ? errno : EPIPE; break; }
        }
        signal(SIGPIPE, old);
        if (bad) io_fail(bad, NULL); else io_ok();
    }
    lee_dec(s);
    return LEE_UNIT;
}

rv lee_IO_procReadLine(rv h, rv w) {
    lee_dec(w);
    kid_t *k = kid_at(h);
    if (!k || !k->out) {
        io_fail(EBADF, "no such child");
        return mk_str("", 0);
    }
    size_t len = 0, cap = 256;
    char *buf = xmalloc(cap);
    int c;
    while ((c = getc(k->out)) != EOF) {
        if (len == cap) buf = xrealloc(buf, cap *= 2);
        buf[len++] = (char)c;
        if (c == '\n') break;
    }
    io_ok();
    rv r = mk_str(buf, len);
    free(buf);
    return r;
}

rv lee_IO_procCloseStdin(rv h, rv w) {
    lee_dec(w);
    kid_t *k = kid_at(h);
    if (k && k->in >= 0) { close(k->in); k->in = -1; }
    return LEE_UNIT;
}

rv lee_IO_procWait(rv h, rv w) {
    lee_dec(w);
    kid_t *k = kid_at(h);
    if (!k) {
        io_fail(EBADF, "no such child");
        return LEE_NAT(127);
    }
    if (k->in >= 0) { close(k->in); k->in = -1; }
    int st = 0;
    while (waitpid(k->pid, &st, 0) < 0 && errno == EINTR) {}
    if (k->out) { fclose(k->out); k->out = NULL; }
    k->pid = 0;
    io_ok();
    return lee_ffi_ret(WIFEXITED(st) ? (uint64_t)WEXITSTATUS(st)
                       : WIFSIGNALED(st) ? 128 + (uint64_t)WTERMSIG(st) : 127);
}
#else
rv lee_IO_envGet(rv name, rv w) {
    lee_dec(name);
    lee_dec(w);
    g_io_code = 1;
    snprintf(g_io_msg, sizeof g_io_msg, "not set");
    return mk_str("", 0);
}
rv lee_IO_currentDir(rv w) { lee_dec(w); return mk_str("", 0); }
rv lee_IO_monoNanos(rv w) { lee_dec(w); return LEE_NAT(0); }
rv lee_IO_unixNanos(rv w) { lee_dec(w); return LEE_NAT(0); }
rv lee_IO_sleep(rv ms, rv w) { lee_dec(ms); lee_dec(w); return LEE_UNIT; }
rv lee_IO_procSpawn(rv cmd, rv args, rv cwd, rv env, rv w) {
    lee_dec(cmd); lee_dec(args); lee_dec(cwd); lee_dec(env); lee_dec(w);
    io_fail(ENOSYS, "no processes");
    return LEE_NAT(0);
}
rv lee_IO_procWrite(rv h, rv s, rv w) { lee_dec(h); lee_dec(s); lee_dec(w); io_fail(ENOSYS, "no processes"); return LEE_UNIT; }
rv lee_IO_procReadLine(rv h, rv w) { lee_dec(h); lee_dec(w); io_fail(ENOSYS, "no processes"); return mk_str("", 0); }
rv lee_IO_procCloseStdin(rv h, rv w) { lee_dec(h); lee_dec(w); return LEE_UNIT; }
rv lee_IO_procWait(rv h, rv w) { lee_dec(h); lee_dec(w); io_fail(ENOSYS, "no processes"); return LEE_NAT(127); }
rv lee_IO_procRun(rv cmd, rv args, rv input, rv cwd, rv env, rv timeout, rv inherit, rv w) {
    lee_dec(cmd); lee_dec(args); lee_dec(input); lee_dec(cwd); lee_dec(w);
    lee_dec(env); lee_dec(timeout); lee_dec(inherit);
    io_fail(ENOSYS, "no processes");
    g_proc_status = 127;
    return mk_str("", 0);
}
#endif

/* `Std.Raw`: memory at byte addresses, unchecked like C (address 0 is
   refused). */
static uint8_t *raw_at(rv a) {
    uint64_t x = lee_ffi_arg(a);
    if (x == 0) lee_panic("Raw: address 0");
    return (uint8_t *)(uintptr_t)x;
}

rv lee_Raw_alloc(rv n, rv w) {
    lee_dec(w);
    uint64_t k = lee_ffi_arg(n);
    return lee_ffi_ret((uint64_t)(uintptr_t)calloc(k ? k : 1, 1));
}

rv lee_Raw_free(rv a, rv w) {
    lee_dec(w);
    uint64_t x = lee_ffi_arg(a);
    if (x) free((void *)(uintptr_t)x);
    return LEE_UNIT;
}

/* Aligned words and bytes are single volatile accesses, so that
   memory-mapped device registers see exactly the program's loads and
   stores (a device may refuse byte-wise access to a word register). */
rv lee_Raw_load64(rv a, rv w) {
    lee_dec(w);
    uint8_t *p = raw_at(a);
    uint64_t v;
    if (((uintptr_t)p & 7) == 0) v = *(volatile uint64_t *)p;
    else memcpy(&v, p, 8);
    return lee_ffi_ret(v);
}

static uint64_t low64(rv v) {
    uint64_t x;
    if (to_u64(v, &x)) {
        lee_dec(v);
        return x;
    }
    rv m = lee_Nat_land(v, from_u128(UINT64_MAX));
    to_u64(m, &x);
    lee_dec(m);
    return x;
}

rv lee_Raw_store64(rv a, rv v, rv w) {
    lee_dec(w);
    uint8_t *p = raw_at(a);
    uint64_t x = low64(v);
    if (((uintptr_t)p & 7) == 0) *(volatile uint64_t *)p = x;
    else memcpy(p, &x, 8);
    return LEE_UNIT;
}

rv lee_Raw_load8(rv a, rv w) {
    lee_dec(w);
    return lee_ffi_ret(*(volatile uint8_t *)raw_at(a));
}

rv lee_Raw_store8(rv a, rv v, rv w) {
    lee_dec(w);
    uint8_t *p = raw_at(a);
    *(volatile uint8_t *)p = (uint8_t)low64(v);
    return LEE_UNIT;
}

/* 16- and 32-bit accesses for device registers (virtio-mmio wants
   32-bit accesses; leeos #9): aligned ones are single volatile accesses. */
rv lee_Raw_load16(rv a, rv w) {
    lee_dec(w);
    uint8_t *p = raw_at(a);
    uint16_t v;
    if (((uintptr_t)p & 1) == 0) v = *(volatile uint16_t *)p;
    else memcpy(&v, p, 2);
    return lee_ffi_ret(v);
}

rv lee_Raw_store16(rv a, rv v, rv w) {
    lee_dec(w);
    uint8_t *p = raw_at(a);
    uint16_t x = (uint16_t)low64(v);
    if (((uintptr_t)p & 1) == 0) *(volatile uint16_t *)p = x;
    else memcpy(p, &x, 2);
    return LEE_UNIT;
}

rv lee_Raw_load32(rv a, rv w) {
    lee_dec(w);
    uint8_t *p = raw_at(a);
    uint32_t v;
    if (((uintptr_t)p & 3) == 0) v = *(volatile uint32_t *)p;
    else memcpy(&v, p, 4);
    return lee_ffi_ret(v);
}

rv lee_Raw_store32(rv a, rv v, rv w) {
    lee_dec(w);
    uint8_t *p = raw_at(a);
    uint32_t x = (uint32_t)low64(v);
    if (((uintptr_t)p & 3) == 0) *(volatile uint32_t *)p = x;
    else memcpy(p, &x, 4);
    return LEE_UNIT;
}

rv lee_panic_prim(rv ty, rv inst, rv msg) {
    (void)ty;
    (void)inst;
    char *m = c_path(msg);
    lee_panic(m);
}

/* ---------------------------------------------------------------------------
 * Entry. */

static rv (*g_run)(void);

static void *run_thread(void *arg) {
    (void)arg;
    lee_dec(g_run());
    return NULL;
}

/* Runs the Lee program's `main` and returns when it ends: on a new thread
   with a 1 GiB stack (on bare targets, `LEE_NO_THREADS`: no threads, the
   main stack). */
static void lee_run_program(void) {
#ifdef LEE_NO_THREADS
    run_thread(NULL);
#else
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, (size_t)1 << 30);
    pthread_t t;
    if (pthread_create(&t, &attr, run_thread, NULL) != 0) lee_panic("cannot start the main thread");
    pthread_join(t, NULL);
#endif
    fflush(stdout);
}

/* What the process main thread does. A library linked in (`--ffi`) may
   define `lee_platform_main` to keep the main thread for itself (a GUI
   event loop must run there on macOS) and call `run_lee` from another
   thread; `run_lee` returns when the Lee program's `main` ends, and the
   hook's result is the exit status. This weak default just runs the
   program. `lee run` calls the same hook from the VM. */
__attribute__((weak)) int lee_platform_main(int argc, char **argv, void (*run_lee)(void)) {
    (void)argc;
    (void)argv;
    run_lee();
    return 0;
}

/* `main : IO UInt32`: its result is the exit status (the low 8 bits). */
static int g_exit;
rv lee_set_exit(rv v) {
    rv x = v;
    while (LEE_IS_PTR(x) && ((lee_obj *)x)->kind == LEE_CTOR && ((lee_obj *)x)->n == 1)
        x = ((lee_ctor_t *)x)->f[0];
    if (LEE_IS_SMALL(x)) g_exit = (int)((x >> 2) & 0xff);
    lee_dec(v);
    return LEE_UNIT;
}

int lee_main(int argc, char **argv, rv (*run)(void)) {
    g_argc = argc;
    g_argv = argv;
    g_run = run;
    static char outbuf[1 << 16];
    setvbuf(stdout, outbuf, _IOFBF, sizeof outbuf);
    int r = lee_platform_main(argc, argv, lee_run_program);
    fflush(stdout);
    return r ? r : g_exit;
}

/* `@[extern_c]` strings. */

char *lee_ffi_str_arg(rv a) {
    str_t *t = as_str(a);
    char *c = xmalloc(t->len + 1);
    memcpy(c, t->s, t->len);
    c[t->len] = 0;
    lee_dec(a);
    return c;
}

/* `Array UInt8` to C: a `malloc`ed copy of the bytes (each element a
   number below 256), its length in `*len`. Consumes `a`. */
uint8_t *lee_ffi_bytes_arg(rv a, uint64_t *len) {
    arr_t *t = as_arr(a);
    uint8_t *b = xmalloc(t->size ? t->size : 1);
    for (size_t i = 0; i < t->size; i++) {
        uint64_t x;
        if (!to_u64(t->a[i], &x)) lee_panic("ffi: an array element is not a byte");
        b[i] = (uint8_t)x;
    }
    *len = t->size;
    lee_dec(a);
    return b;
}

/* A C function's `malloc`ed buffer of `len` bytes as an array; frees it. */
rv lee_ffi_bytes_ret(uint64_t p, uint64_t len) {
    uint8_t *b = (uint8_t *)(uintptr_t)p;
    arr_t *t = mk_arr(b ? len : 0);
    for (uint64_t i = 0; b && i < len; i++) t->a[t->size++] = LEE_NAT(b[i]);
    free(b);
    return (rv)t;
}

/* An array of numbers below 2^64 as a `malloc`ed `uint64_t` buffer for C
   (consumes the array); the caller frees it. */
uint64_t *lee_ffi_words_arg(rv a, uint64_t *len) {
    arr_t *t = as_arr(a);
    uint64_t *w = xmalloc((t->size ? t->size : 1) * sizeof(uint64_t));
    for (size_t i = 0; i < t->size; i++)
        if (!to_u64(t->a[i], &w[i])) lee_panic("ffi: an array element does not fit in 64 bits");
    *len = t->size;
    lee_dec(a);
    return w;
}

/* A C function's `malloc`ed buffer of `len` words as an array; frees it. */
rv lee_ffi_words_ret(uint64_t p, uint64_t len) {
    uint64_t *w = (uint64_t *)(uintptr_t)p;
    arr_t *t = mk_arr(w ? len : 0);
    for (uint64_t i = 0; w && i < len; i++) t->a[t->size++] = lee_ffi_ret(w[i]);
    free(w);
    return (rv)t;
}

/* A float array's doubles for C, not copied: valid during the call (the
   wrapper drops the array after it). */
const double *lee_ffi_floats_arg(rv a, uint64_t *len) {
    farr_t *t = as_farr(a);
    *len = t->size;
    return t->a;
}

/* A C function's `malloc`ed buffer of `len` doubles as a float array; frees it. */
rv lee_ffi_floats_ret(uint64_t p, uint64_t len) {
    double *b = (double *)(uintptr_t)p;
    farr_t *t = mk_farr(b ? len : 0);
    if (b) {
        for (uint64_t i = 0; i < len; i++) t->a[i] = isnan(b[i]) ? NAN : b[i];
        t->size = len;
    }
    free(b);
    return (rv)t;
}

rv lee_ffi_str_ret(uint64_t p) {
    const char *c = (const char *)(uintptr_t)p;
    return c ? mk_str(c, strlen(c)) : mk_str("", 0);
}
