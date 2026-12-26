#include <stdint.h>

/* From the Lee runtime: call a Lee function handed to C. */
uint64_t lee_callback(uint64_t f, uint32_t n, ...);

/* Applies `f` to 0, 1, …, n - 1 and sums the results. */
uint64_t lee_test_sum_map(uint64_t f, uint64_t n) {
    uint64_t s = 0;
    for (uint64_t i = 0; i < n; i++) s += lee_callback(f, 1, i);
    return s;
}

/* Folds `g` (two arguments) over 1..n starting from `z`. */
uint64_t lee_test_fold(uint64_t g, uint64_t z, uint64_t n) {
    for (uint64_t i = 1; i <= n; i++) z = lee_callback(g, 2, z, i);
    return z;
}
