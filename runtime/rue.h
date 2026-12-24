/* The Rue runtime: values, reference counting and primitives.
 *
 * A value `rv` is a machine word:
 *   ...01  a natural number below 2^62, shifted left by 2;
 *   ...11  a constructor without fields, its tag shifted left by 2;
 *   ...00  a pointer to a heap object (`rue_obj`).
 * Heap objects carry a reference count; a count of 0 marks an object that
 * is never freed (literals, global constants).
 *
 * Every function takes ownership of its arguments and returns an owned
 * result, except `rue_tag` and `rue_proj`, which borrow.
 *
 * The primitives must agree with the VM (crates/rue-vm/src/vm.rs) and with
 * their Rue definitions; see doc/trust.md. */
#ifndef RUE_H
#define RUE_H

#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

typedef uintptr_t rv;

#define RUE_NAT(n) ((((rv)(n)) << 2) | 1)
#define RUE_TAG(t) ((((rv)(t)) << 2) | 3)
#define RUE_UNIT RUE_TAG(0)
#define RUE_IS_PTR(v) (((v) & 3) == 0)
#define RUE_IS_SMALL(v) (((v) & 3) == 1)
#define RUE_SMALL_MAX ((((uint64_t)1) << 62) - 1)

enum { RUE_CTOR, RUE_CLOS, RUE_BIG, RUE_STR, RUE_ARR };

typedef struct rue_obj {
    int64_t rc;
    uint32_t kind, tag;
} rue_obj;

typedef rv (*rue_fn)(rv *args);

void rue_free(rv v);

/* Constructors and pattern matching. */
rv rue_ctor(uint32_t tag, uint32_t n, ...);
uint32_t rue_tag_slow(rv v);
rv rue_proj_slow(rv v, uint32_t i);

/* Closures: `fn` takes `arity` owned arguments, the captured ones first. */
rv rue_pap(rue_fn fn, uint32_t arity, uint32_t n, ...);
rv rue_apply(rv f, uint32_t n, ...);
rv rue_apply_arr(rv f, uint32_t n, rv *args);

/* Literals and constants. */
rv rue_nat_dec(const char *digits);
rv rue_str_lit(const char *utf8, size_t len);
rv rue_persist(rv v);
_Noreturn void rue_panic(const char *msg);

/* Program entry: runs `run` on a large stack. */
int rue_main(int argc, char **argv, rv (*run)(void));

/* `@[extern_c]` and `@[export_c]`: a `Nat` below 2^64 as a `uint64_t`
   (consumed; panics if it is larger) and back. */
uint64_t rue_ffi_arg(rv a);
rv rue_ffi_ret(uint64_t x);
/* A string for C: a NUL-terminated copy to free (consumes `a`); and a
   string from C (copied; NULL is ""). */
char *rue_ffi_str_arg(rv a);
rv rue_ffi_str_ret(uint64_t p);

/* Primitives, by their VM names (`.` and `?`, `!` spelled out). */
rv rue_Nat_add_big(rv a, rv b);
rv rue_Nat_sub_big(rv a, rv b);
rv rue_Nat_mul_big(rv a, rv b);
rv rue_Nat_div_big(rv a, rv b);
rv rue_Nat_mod_big(rv a, rv b);
rv rue_Nat_pow(rv a, rv b);
rv rue_Nat_beq_big(rv a, rv b);
rv rue_Nat_ble_big(rv a, rv b);
rv rue_Nat_succ(rv a);
rv rue_Nat_decEq(rv a, rv b);
rv rue_Nat_repr(rv a);
rv rue_Nat_land(rv a, rv b);
rv rue_Nat_lor(rv a, rv b);
rv rue_Nat_xor(rv a, rv b);
rv rue_Nat_shiftLeft(rv a, rv b);
rv rue_Nat_shiftRight(rv a, rv b);
rv rue_String_hash(rv s);
rv rue_String_append(rv a, rv b);
rv rue_String_length(rv s);
rv rue_String_toList(rv s);
rv rue_String_ofList(rv l);
rv rue_String_singleton(rv c);
rv rue_String_beq(rv a, rv b);
rv rue_String_push(rv s, rv c);
rv rue_String_get_q(rv s, rv i);
rv rue_String_take(rv s, rv n);
rv rue_String_drop(rv s, rv n);
rv rue_String_extract(rv s, rv b, rv e);
rv rue_String_isPrefixOf(rv p, rv s);
rv rue_Array_ofList(rv ty, rv l);
rv rue_Array_empty(rv ty);
rv rue_Array_size(rv ty, rv a);
rv rue_Array_get_x(rv ty, rv inst, rv a, rv i);
rv rue_Array_getD(rv ty, rv a, rv i, rv d);
rv rue_Array_get_q(rv ty, rv a, rv i);
rv rue_Array_set_x(rv ty, rv a, rv i, rv v);
rv rue_Array_push(rv ty, rv a, rv v);
rv rue_Array_pop(rv ty, rv a);
rv rue_IO_print(rv s, rv w);
rv rue_IO_println(rv s, rv w);
rv rue_IO_getLine(rv w);
rv rue_IO_getArgs(rv w);
rv rue_IO_readFile(rv path, rv w);
rv rue_Raw_alloc(rv n, rv w);
rv rue_Raw_free(rv a, rv w);
rv rue_Raw_load64(rv a, rv w);
rv rue_Raw_store64(rv a, rv v, rv w);
rv rue_Raw_load8(rv a, rv w);
rv rue_Raw_store8(rv a, rv v, rv w);
rv rue_IO_writeFile(rv path, rv s, rv w);
rv rue_panic_prim(rv ty, rv inst, rv msg);

/* ---- Fast paths, inline. ---- */

typedef struct { rue_obj h; uint32_t n; rv f[]; } rue_ctor_t;

static inline void rue_inc(rv v) {
    if (RUE_IS_PTR(v) && ((rue_obj *)v)->rc > 0) ((rue_obj *)v)->rc++;
}

static inline void rue_dec(rv v) {
    if (RUE_IS_PTR(v) && ((rue_obj *)v)->rc > 0 && --((rue_obj *)v)->rc == 0) rue_free(v);
}

/* Borrows. */
static inline uint32_t rue_tag(rv v) {
    if ((v & 3) == 3) return (uint32_t)(v >> 2);
    if (RUE_IS_PTR(v) && ((rue_obj *)v)->kind == RUE_CTOR) return ((rue_obj *)v)->tag;
    return rue_tag_slow(v);
}

/* Borrows v, returns an owned field. */
static inline rv rue_proj(rv v, uint32_t i) {
    if (RUE_IS_PTR(v) && ((rue_obj *)v)->kind == RUE_CTOR) {
        rv f = ((rue_ctor_t *)v)->f[i];
        rue_inc(f);
        return f;
    }
    return rue_proj_slow(v, i);
}

#define RUE_BOTH_SMALL(a, b) (RUE_IS_SMALL(a) && RUE_IS_SMALL(b))
#define RUE_V(a) ((uint64_t)((a) >> 2))

static inline rv rue_Nat_add(rv a, rv b) {
    if (RUE_BOTH_SMALL(a, b)) {
        uint64_t s = RUE_V(a) + RUE_V(b);
        if (s <= RUE_SMALL_MAX) return RUE_NAT(s);
    }
    return rue_Nat_add_big(a, b);
}

static inline rv rue_Nat_sub(rv a, rv b) {
    if (RUE_BOTH_SMALL(a, b)) return RUE_NAT(a > b ? RUE_V(a) - RUE_V(b) : 0);
    return rue_Nat_sub_big(a, b);
}

static inline rv rue_Nat_mul(rv a, rv b) {
    if (RUE_BOTH_SMALL(a, b)) {
        uint64_t p;
        if (!__builtin_mul_overflow(RUE_V(a), RUE_V(b), &p) && p <= RUE_SMALL_MAX) return RUE_NAT(p);
    }
    return rue_Nat_mul_big(a, b);
}

static inline rv rue_Nat_div(rv a, rv b) {
    if (RUE_BOTH_SMALL(a, b)) return RUE_NAT(RUE_V(b) == 0 ? 0 : RUE_V(a) / RUE_V(b));
    return rue_Nat_div_big(a, b);
}

static inline rv rue_Nat_mod(rv a, rv b) {
    if (RUE_BOTH_SMALL(a, b)) return RUE_NAT(RUE_V(b) == 0 ? RUE_V(a) : RUE_V(a) % RUE_V(b));
    return rue_Nat_mod_big(a, b);
}

static inline rv rue_Nat_beq(rv a, rv b) {
    if (RUE_BOTH_SMALL(a, b)) return RUE_TAG(a == b);
    return rue_Nat_beq_big(a, b);
}

static inline rv rue_Nat_ble(rv a, rv b) {
    if (RUE_BOTH_SMALL(a, b)) return RUE_TAG(a <= b);
    return rue_Nat_ble_big(a, b);
}

#endif
