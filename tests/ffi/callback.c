#include <stdint.h>

/* Defined by the Lee program (`@[export_c "lee_step"]`). */
uint64_t lee_step(uint64_t x);

uint64_t lee_test_apply_n(uint64_t n, uint64_t x) {
    for (uint64_t i = 0; i < n; i++) x = lee_step(x);
    return x;
}

/* An `IO` function exported by the program: it prints, then returns. */
uint64_t lee_report(uint64_t k);

uint64_t lee_test_report_all(uint64_t n) {
    uint64_t s = 0;
    for (uint64_t i = 1; i <= n; i++) s += lee_report(i);
    return s;
}
