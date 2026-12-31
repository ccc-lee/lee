/* The Lee runtime: values, reference counting and primitives.
 *
 * A value `rv` is a machine word:
 *   ...01  a natural number below 2^62, shifted left by 2;
 *   ...11  a constructor without fields, its tag shifted left by 2;
 *   ...00  a pointer to a heap object (`lee_obj`).
 * Heap objects carry a reference count; a count of 0 marks an object that
 * is never freed (literals, global constants).
 *
 * Every function takes ownership of its arguments and returns an owned
 * result, except `lee_tag` and `lee_proj`, which borrow.
 *
 * The primitives must agree with the VM (crates/lee-vm/src/vm.rs) and with
 * their Lee definitions; see doc/trust.md. */
#ifndef LEE_H
#define LEE_H

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdlib.h>

typedef uintptr_t rv;

#define LEE_NAT(n) ((((rv)(n)) << 2) | 1)
#define LEE_TAG(t) ((((rv)(t)) << 2) | 3)
#define LEE_UNIT LEE_TAG(0)
#define LEE_IS_PTR(v) (((v) & 3) == 0)
#define LEE_IS_SMALL(v) (((v) & 3) == 1)
#define LEE_SMALL_MAX ((((uint64_t)1) << 62) - 1)

enum { LEE_CTOR, LEE_CLOS, LEE_BIG, LEE_STR, LEE_ARR, LEE_FARR };

/* The header is one word, so that a cons cell is three: the count, the
 * kind and constructor tag (at most 4096 constructors), and a
 * constructor's number of fields. */
typedef struct lee_obj {
    int32_t rc;
    uint16_t kind : 4, tag : 12;
    uint16_t n;
} lee_obj;

typedef rv (*lee_fn)(rv *args);

void lee_free(rv v);

/* Constructors and pattern matching. */
rv lee_ctor(uint32_t tag, uint32_t n, ...);
uint32_t lee_tag_slow(rv v);
rv lee_proj_slow(rv v, uint32_t i);

/* Closures: `fn` takes `arity` owned arguments, the captured ones first. */
rv lee_pap(lee_fn fn, uint32_t arity, uint32_t n, ...);
rv lee_apply(rv f, uint32_t n, ...);
rv lee_apply_arr(rv f, uint32_t n, rv *args);

/* Literals and constants. */
rv lee_nat_dec(const char *digits);
rv lee_str_lit(const char *utf8, size_t len);
rv lee_persist(rv v);
_Noreturn void lee_panic(const char *msg);

/* Program entry: runs `run` on a large stack. */
int lee_main(int argc, char **argv, rv (*run)(void));
rv lee_set_exit(rv v);
/* The hook for the process main thread (see lee.c); a `--ffi` library may define it. */
int lee_platform_main(int argc, char **argv, void (*run_lee)(void));

/* `@[extern_c]` and `@[export_c]`: a `Nat` below 2^64 as a `uint64_t`
   (consumed; panics if it is larger) and back. */
uint64_t lee_ffi_arg(rv a);
rv lee_ffi_ret(uint64_t x);
/* A string for C: a NUL-terminated copy to free (consumes `a`); and a
   string from C (copied; NULL is ""). */
char *lee_ffi_str_arg(rv a);
rv lee_ffi_str_ret(uint64_t p);
uint8_t *lee_ffi_bytes_arg(rv a, uint64_t *len);
rv lee_ffi_bytes_ret(uint64_t p, uint64_t len);
const double *lee_ffi_floats_arg(rv a, uint64_t *len);
uint64_t *lee_ffi_words_arg(rv a, uint64_t *len);
rv lee_ffi_words_ret(uint64_t p, uint64_t len);
rv lee_ffi_floats_ret(uint64_t p, uint64_t len);
/* Calls a Lee function handed to C (`@[extern_c]` argument of type
   `UInt64 → … → UInt64`) with `n` numbers; the handle is valid during
   the call that received it. */
uint64_t lee_callback(uint64_t f, uint32_t n, ...);

/* Primitives, by their VM names (`.` and `?`, `!` spelled out). */
rv lee_Nat_add_big(rv a, rv b);
rv lee_Nat_sub_big(rv a, rv b);
rv lee_Nat_mul_big(rv a, rv b);
rv lee_Nat_div_big(rv a, rv b);
rv lee_Nat_mod_big(rv a, rv b);
rv lee_Nat_pow(rv a, rv b);
rv lee_Nat_beq_big(rv a, rv b);
rv lee_Nat_ble_big(rv a, rv b);
rv lee_Nat_succ(rv a);
rv lee_Nat_decEq(rv a, rv b);
rv lee_Nat_repr(rv a);
rv lee_Nat_land(rv a, rv b);
rv lee_Nat_lor(rv a, rv b);
rv lee_Nat_xor(rv a, rv b);
rv lee_Nat_shiftLeft(rv a, rv b);
rv lee_Nat_shiftRight(rv a, rv b);
rv lee_String_hash(rv s);
rv lee_String_append(rv a, rv b);
rv lee_String_length(rv s);
rv lee_String_toList(rv s);
rv lee_String_ofList(rv l);
rv lee_String_singleton(rv c);
rv lee_String_beq(rv a, rv b);
rv lee_String_push(rv s, rv c);
rv lee_String_get_q(rv s, rv i);
rv lee_String_take(rv s, rv n);
rv lee_String_drop(rv s, rv n);
rv lee_String_extract(rv s, rv b, rv e);
rv lee_String_isPrefixOf(rv p, rv s);
rv lee_Array_ofList(rv ty, rv l);
rv lee_Array_empty(rv ty);
rv lee_Array_size(rv ty, rv a);
rv lee_Array_get_x(rv ty, rv inst, rv a, rv i);
rv lee_Array_getD(rv ty, rv a, rv i, rv d);
rv lee_Array_get_q(rv ty, rv a, rv i);
rv lee_Array_set_x(rv ty, rv a, rv i, rv v);
rv lee_Array_push(rv ty, rv a, rv v);
rv lee_Array_pop(rv ty, rv a);
rv lee_IO_print(rv s, rv w);
rv lee_IO_println(rv s, rv w);
rv lee_IO_getLine(rv w);
rv lee_IO_getArgs(rv w);
rv lee_IO_readFile(rv path, rv w);
rv lee_Raw_alloc(rv n, rv w);
rv lee_Raw_free(rv a, rv w);
rv lee_Raw_load64(rv a, rv w);
rv lee_Raw_store64(rv a, rv v, rv w);
rv lee_Raw_load8(rv a, rv w);
rv lee_Raw_load16(rv a, rv w);
rv lee_Raw_store16(rv a, rv v, rv w);
rv lee_Raw_load32(rv a, rv w);
rv lee_Raw_store32(rv a, rv v, rv w);
rv lee_Raw_store8(rv a, rv v, rv w);
rv lee_IO_writeFile(rv path, rv s, rv w);
rv lee_IO_eprint(rv s, rv w);
rv lee_IO_exit(rv code, rv w);
rv lee_IO_errno(rv w);
rv lee_IO_errmsg(rv w);
rv lee_IO_fsRead(rv path, rv w);
rv lee_IO_fsReadBytes(rv path, rv w);
rv lee_IO_fsWriteBytes(rv path, rv b, rv w);
rv lee_IO_fsReadRange(rv path, rv off, rv len, rv w);
rv lee_IO_refNew(rv ty, rv a, rv w);
rv lee_IO_refGet(rv ty, rv r, rv w);
rv lee_IO_refSet(rv ty, rv r, rv v, rv w);
rv lee_IO_netConnect(rv host, rv port, rv w);
rv lee_IO_netListen(rv host, rv port, rv w);
rv lee_IO_udpBind(rv host, rv port, rv w);
rv lee_IO_netAccept(rv sock, rv w);
rv lee_IO_netSend(rv sock, rv b, rv w);
rv lee_IO_udpSendTo(rv sock, rv host, rv port, rv b, rv w);
rv lee_IO_netRecv(rv sock, rv max, rv w);
rv lee_IO_udpRecvFrom(rv sock, rv max, rv w);
rv lee_IO_netClose(rv sock, rv w);
rv lee_IO_netLocalPort(rv sock, rv w);
rv lee_IO_netPeer(rv w);
rv lee_IO_netPoll(rv sock, rv ms, rv w);
rv lee_IO_tlsConnect(rv host, rv port, rv ca, rv w);
rv lee_IO_tlsListen(rv host, rv port, rv cert, rv key, rv w);
rv lee_IO_dnsResolve(rv host, rv w);
rv lee_IO_fsWrite(rv path, rv s, rv w);
rv lee_IO_fsAppend(rv path, rv s, rv w);
rv lee_IO_fsRemoveFile(rv path, rv w);
rv lee_IO_fsRemoveDir(rv path, rv w);
rv lee_IO_fsCreateDir(rv path, rv w);
rv lee_IO_fsReadDir(rv path, rv w);
rv lee_IO_fsRename(rv src, rv dst, rv w);
rv lee_IO_fsKind(rv path, rv w);
rv lee_Float_ofSciPos(rv m, rv e);
rv lee_Float_ofSciNeg(rv m, rv e);
rv lee_Float_un(rv op, rv a);
rv lee_Float_bin(rv op, rv a, rv b);
rv lee_Float_toSci(rv a);
rv lee_IO_envGet(rv name, rv w);
rv lee_IO_currentDir(rv w);
rv lee_IO_monoNanos(rv w);
rv lee_IO_unixNanos(rv w);
rv lee_IO_sleep(rv ms, rv w);
rv lee_IO_procRun(rv cmd, rv args, rv input, rv cwd, rv env, rv timeout, rv inherit, rv w);
rv lee_IO_procStatus(rv w);
rv lee_IO_procSpawn(rv cmd, rv args, rv cwd, rv env, rv w);
rv lee_IO_procWrite(rv h, rv s, rv w);
rv lee_IO_procReadLine(rv h, rv w);
rv lee_IO_procCloseStdin(rv h, rv w);
rv lee_IO_procWait(rv h, rv w);
rv lee_IO_procStderr(rv w);
rv lee_panic_prim(rv ty, rv inst, rv msg);

/* ---- Fast paths, inline. ---- */

typedef struct { lee_obj h; rv f[]; } lee_ctor_t;

static inline void lee_inc(rv v) {
    if (LEE_IS_PTR(v) && ((lee_obj *)v)->rc > 0) ((lee_obj *)v)->rc++;
}

static inline void lee_dec(rv v) {
    if (LEE_IS_PTR(v) && ((lee_obj *)v)->rc > 0 && --((lee_obj *)v)->rc == 0) lee_free(v);
}

/* Borrows. */
static inline uint32_t lee_tag(rv v) {
    if ((v & 3) == 3) return (uint32_t)(v >> 2);
    if ((v & 3) == 1) return v != LEE_NAT(0); /* a small Nat: zero or succ */
    if (LEE_IS_PTR(v) && ((lee_obj *)v)->kind == LEE_CTOR) return ((lee_obj *)v)->tag;
    return lee_tag_slow(v);
}

/* Borrows v, returns an owned field. */
static inline rv lee_proj(rv v, uint32_t i) {
    if (LEE_IS_PTR(v) && ((lee_obj *)v)->kind == LEE_CTOR) {
        rv f = ((lee_ctor_t *)v)->f[i];
        lee_inc(f);
        return f;
    }
    if ((v & 3) == 1) return v - 4; /* the predecessor of a small Nat (not 0) */
    return lee_proj_slow(v, i);
}

/* Taking a constructor apart: when the arm that projects the fields of `v`
 * holds its only reference, the fields move out (no increments) and only
 * the cell is freed; `mask` has a bit for each field that moved, and the
 * others are released. */
static inline int lee_unique_ctor(rv v) {
    return LEE_IS_PTR(v) && ((lee_obj *)v)->rc == 1 && ((lee_obj *)v)->kind == LEE_CTOR;
}
#define LEE_FIELD(v, i) (((lee_ctor_t *)(v))->f[i])
void lee_free_shell(rv v, uint64_t mask);
rv lee_take_shell(rv v, uint64_t mask);

/* Inline fast paths of the small-object allocator (8-byte size classes;
 * class k holds objects of k words): constructors of 1 to 3 fields, and
 * freeing a cell whose fields were all moved out. */
#ifdef LEE_PLAIN_MALLOC
#define lee_ctor1(t, a) lee_ctor((t), 1, (a))
#define lee_ctor2(t, a, b) lee_ctor((t), 2, (a), (b))
#define lee_ctor3(t, a, b, c) lee_ctor((t), 3, (a), (b), (c))
#define lee_free_shell_i(v, m) lee_free_shell((v), (m))
#else
extern void *lee_free_lists[];
void *lee_cell_slow(uint32_t n);
/* A 64 KB page of small objects of one size (lee.c). */
typedef struct lee_page {
    void *free;
    struct lee_page *next;
    uint32_t k, queued;
} lee_page_t;
void lee_page_enqueue(lee_page_t *pg);
extern lee_page_t *lee_cur_page[];
/* A cell of a class's current page goes straight back on its allocation
   list (reused while hot); any other onto its own page's list. */
static inline void lee_page_free(void *p) {
    lee_page_t *pg = (lee_page_t *)((uintptr_t)p & ~(uintptr_t)0xFFFF);
    if (lee_cur_page[pg->k] == pg) {
        *(void **)p = lee_free_lists[pg->k];
        lee_free_lists[pg->k] = p;
        return;
    }
    *(void **)p = pg->free;
    pg->free = p;
    if (!pg->queued) lee_page_enqueue(pg);
}
static inline lee_ctor_t *lee_cell(uint32_t tag, uint32_t n) {
    void *p = lee_free_lists[n + 1];
    if (p) lee_free_lists[n + 1] = *(void **)p;
    else p = lee_cell_slow(n);
    lee_ctor_t *c = (lee_ctor_t *)p;
    c->h.rc = 1;
    c->h.kind = LEE_CTOR;
    c->h.tag = tag;
    c->h.n = (uint16_t)n;
    return c;
}
static inline rv lee_ctor1(uint32_t t, rv a) {
    lee_ctor_t *c = lee_cell(t, 1);
    c->f[0] = a;
    return (rv)c;
}
static inline rv lee_ctor2(uint32_t t, rv a, rv b) {
    lee_ctor_t *c = lee_cell(t, 2);
    c->f[0] = a;
    c->f[1] = b;
    return (rv)c;
}
static inline rv lee_ctor3(uint32_t t, rv a, rv b, rv d) {
    lee_ctor_t *c = lee_cell(t, 3);
    c->f[0] = a;
    c->f[1] = b;
    c->f[2] = d;
    return (rv)c;
}
/* Reuse (Back.lee's `ctorAt`, tag < 4096): the token's cell when it has
   the same number of fields, else a new cell. */
void lee_drop_token(rv t);
static inline lee_ctor_t *lee_cell_at(rv t, uint32_t tag, uint32_t n) {
    if (t && ((lee_obj *)t)->n == n) {
        ((lee_obj *)t)->tag = tag;
        return (lee_ctor_t *)t;
    }
    if (t) lee_drop_token(t);
    return lee_cell(tag, n);
}
static inline rv lee_ctor_at1(rv t, uint32_t tag, rv a) {
    lee_ctor_t *c = lee_cell_at(t, tag, 1);
    c->f[0] = a;
    return (rv)c;
}
static inline rv lee_ctor_at2(rv t, uint32_t tag, rv a, rv b) {
    lee_ctor_t *c = lee_cell_at(t, tag, 2);
    c->f[0] = a;
    c->f[1] = b;
    return (rv)c;
}
static inline rv lee_ctor_at3(rv t, uint32_t tag, rv a, rv b, rv d) {
    lee_ctor_t *c = lee_cell_at(t, tag, 3);
    c->f[0] = a;
    c->f[1] = b;
    c->f[2] = d;
    return (rv)c;
}
static inline void lee_free_shell_i(rv v, uint64_t mask) {
    uint32_t n = ((lee_obj *)v)->n;
    if (n < 32 && mask == ((1ULL << n) - 1)) {
        lee_page_free((void *)v);
    } else {
        lee_free_shell(v, mask);
    }
}
#endif
void lee_drop_token(rv t);
rv lee_ctor_at(rv t, uint32_t tag, uint32_t n, ...);

#define LEE_BOTH_SMALL(a, b) (LEE_IS_SMALL(a) && LEE_IS_SMALL(b))
#define LEE_V(a) ((uint64_t)((a) >> 2))

static inline rv lee_Nat_add(rv a, rv b) {
    if (LEE_BOTH_SMALL(a, b)) {
        uint64_t s = LEE_V(a) + LEE_V(b);
        if (s <= LEE_SMALL_MAX) return LEE_NAT(s);
    }
    return lee_Nat_add_big(a, b);
}

static inline rv lee_Nat_sub(rv a, rv b) {
    if (LEE_BOTH_SMALL(a, b)) return LEE_NAT(a > b ? LEE_V(a) - LEE_V(b) : 0);
    return lee_Nat_sub_big(a, b);
}

static inline rv lee_Nat_mul(rv a, rv b) {
    if (LEE_BOTH_SMALL(a, b)) {
        uint64_t p;
        if (!__builtin_mul_overflow(LEE_V(a), LEE_V(b), &p) && p <= LEE_SMALL_MAX) return LEE_NAT(p);
    }
    return lee_Nat_mul_big(a, b);
}

static inline rv lee_Nat_div(rv a, rv b) {
    if (LEE_BOTH_SMALL(a, b)) return LEE_NAT(LEE_V(b) == 0 ? 0 : LEE_V(a) / LEE_V(b));
    return lee_Nat_div_big(a, b);
}

static inline rv lee_Nat_mod(rv a, rv b) {
    if (LEE_BOTH_SMALL(a, b)) return LEE_NAT(LEE_V(b) == 0 ? LEE_V(a) : LEE_V(a) % LEE_V(b));
    /* A small a is below every big b: `x % 2^64`, as every UInt64 operation
       and every number from an `@[extern_c]` function does. */
    if (LEE_IS_SMALL(a) && LEE_IS_PTR(b)) {
        lee_dec(b);
        return a;
    }
    return lee_Nat_mod_big(a, b);
}

static inline rv lee_Nat_beq(rv a, rv b) {
    if (LEE_BOTH_SMALL(a, b)) return LEE_TAG(a == b);
    return lee_Nat_beq_big(a, b);
}

static inline rv lee_Nat_ble(rv a, rv b) {
    if (LEE_BOTH_SMALL(a, b)) return LEE_TAG(a <= b);
    return lee_Nat_ble_big(a, b);
}

/* Typed Float code (compiler/back/Back.lee keeps a Float that flows only
   into Float operations in a C double). */
double lee_f_of(rv v);
rv lee_f_box(double d);
/* FloatArray: a block of doubles; `_d` variants give or take a double. */
rv lee_FloatArray_ofArray(rv a);
rv lee_FloatArray_toArray(rv a);
rv lee_FloatArray_size(rv a);
rv lee_FloatArray_get_x(rv a, rv i);
double lee_FloatArray_get_d_slow(rv a, rv i);
rv lee_FloatArray_set_x(rv a, rv i, rv v);
rv lee_FloatArray_set_d_slow(rv a, rv i, double v);
rv lee_FloatArray_push(rv a, rv v);
rv lee_FloatArray_push_d(rv a, double v);
rv lee_FloatArray_pop(rv a);
double *lee_FloatArray_data(rv a);
double lee_f_un_d(uint64_t op, double x);
double lee_f_bin_d(uint64_t op, double x, double y);
double lee_f_sci_d(rv m, rv e, int neg);
static inline double lee_f_bin_i(uint64_t op, double x, double y) {
    switch (op) {
    case 0: return x + y;
    case 1: return x - y;
    case 2: return x * y;
    case 3: return x / y;
    default: return lee_f_bin_d(op, x, y);
    }
}
static inline int lee_f_cmp(uint64_t op, double x, double y) {
    return op == 6 ? x < y : op == 7 ? x <= y : x == y;
}

/* FloatArray fast paths: an index in range (and, to set, an unshared array). */
typedef struct { lee_obj h; size_t size, cap; double *a; } lee_farr_t;

static inline double lee_FloatArray_get_d(rv v, rv i) {
    if (LEE_IS_PTR(v) && ((lee_obj *)v)->kind == LEE_FARR && LEE_IS_SMALL(i) &&
        LEE_V(i) < ((lee_farr_t *)v)->size) {
        double d = ((lee_farr_t *)v)->a[LEE_V(i)];
        lee_dec(v);
        return d;
    }
    return lee_FloatArray_get_d_slow(v, i);
}

/* Borrowing reads (compiler/back/Back.lee): the array is not consumed. */
static inline double lee_FloatArray_get_b(rv v, rv i) {
    if (LEE_IS_PTR(v) && ((lee_obj *)v)->kind == LEE_FARR && LEE_IS_SMALL(i) &&
        LEE_V(i) < ((lee_farr_t *)v)->size)
        return ((lee_farr_t *)v)->a[LEE_V(i)];
    lee_inc(v);
    return lee_FloatArray_get_d_slow(v, i);
}

static inline rv lee_FloatArray_size_b(rv v) {
    lee_inc(v);
    return lee_FloatArray_size(v);
}

typedef struct { lee_obj h; size_t size, cap; rv *a; } lee_arr_t;

static inline rv lee_Array_get_b(rv v, rv i) {
    if (LEE_IS_PTR(v) && ((lee_obj *)v)->kind == LEE_ARR && LEE_IS_SMALL(i) &&
        LEE_V(i) < ((lee_arr_t *)v)->size) {
        rv r = ((lee_arr_t *)v)->a[LEE_V(i)];
        lee_inc(r);
        return r;
    }
    lee_inc(v);
    return lee_Array_get_x(LEE_TAG(0), LEE_TAG(0), v, i);
}

static inline rv lee_Array_size_b(rv v) {
    if (LEE_IS_PTR(v) && ((lee_obj *)v)->kind == LEE_ARR) return LEE_NAT(((lee_arr_t *)v)->size);
    lee_inc(v);
    return lee_Array_size(LEE_TAG(0), v);
}

static inline rv lee_FloatArray_set_d(rv v, rv i, double d) {
    if (LEE_IS_PTR(v) && ((lee_obj *)v)->kind == LEE_FARR && ((lee_obj *)v)->rc == 1 &&
        LEE_IS_SMALL(i) && LEE_V(i) < ((lee_farr_t *)v)->size) {
        ((lee_farr_t *)v)->a[LEE_V(i)] = d;
        return v;
    }
    return lee_FloatArray_set_d_slow(v, i, d);
}

#endif
