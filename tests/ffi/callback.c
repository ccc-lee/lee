#include <stdint.h>

/* Defined by the Rue program (`@[export_c "rue_step"]`). */
uint64_t rue_step(uint64_t x);

uint64_t rue_test_apply_n(uint64_t n, uint64_t x) {
    for (uint64_t i = 0; i < n; i++) x = rue_step(x);
    return x;
}
