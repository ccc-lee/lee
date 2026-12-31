#include <stdint.h>
#include <stdlib.h>

uint64_t lee_test_wsum(const uint64_t *a, uint64_t n) {
    uint64_t s = 0;
    for (uint64_t i = 0; i < n; i++) s += a[i];
    return s;
}

uint64_t *lee_test_wdouble(const uint64_t *a, uint64_t n, uint64_t *out_len) {
    uint64_t *r = malloc((n ? n : 1) * sizeof(uint64_t));
    for (uint64_t i = 0; i < n; i++) r[i] = a[i] * 2;
    *out_len = n;
    return r;
}

uint64_t *lee_test_wiota(uint64_t n, uint64_t *out_len) {
    uint64_t *r = malloc((n ? n : 1) * sizeof(uint64_t));
    for (uint64_t i = 0; i < n; i++) r[i] = i;
    *out_len = n;
    return r;
}
