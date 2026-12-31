#include <stdint.h>
#include <stdlib.h>

double *lee_test_fscale(const double *a, uint64_t n, uint64_t k, uint64_t *out_len) {
    double *r = malloc((n ? n : 1) * sizeof(double));
    for (uint64_t i = 0; i < n; i++) r[i] = a[i] * (double)k;
    *out_len = n;
    return r;
}

double *lee_test_fadd(const double *a, uint64_t na, const double *b, uint64_t nb, uint64_t *out_len) {
    uint64_t n = na < nb ? na : nb;
    double *r = malloc((n ? n : 1) * sizeof(double));
    for (uint64_t i = 0; i < n; i++) r[i] = a[i] + b[i];
    *out_len = n;
    return r;
}

uint64_t lee_test_flen(const double *a, uint64_t n) {
    (void)a;
    return n;
}
