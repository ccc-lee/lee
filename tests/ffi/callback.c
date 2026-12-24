#include <stdint.h>

/* Defined by the Rue program (`@[export_c "rue_step"]`). */
uint64_t rue_step(uint64_t x);

uint64_t rue_test_apply_n(uint64_t n, uint64_t x) {
    for (uint64_t i = 0; i < n; i++) x = rue_step(x);
    return x;
}

/* An `IO` function exported by the program: it prints, then returns. */
uint64_t rue_report(uint64_t k);

uint64_t rue_test_report_all(uint64_t n) {
    uint64_t s = 0;
    for (uint64_t i = 1; i <= n; i++) s += rue_report(i);
    return s;
}
