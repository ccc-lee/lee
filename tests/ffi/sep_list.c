#include <stdint.h>
#include <stdlib.h>

/* Word addresses: address a is the 64-bit word at byte address 8 * a. */
uint64_t rue_sep_alloc(uint64_t n) { return (uint64_t)(uintptr_t)calloc(n, 8) / 8; }
uint64_t rue_sep_load(uint64_t a) { return *(uint64_t *)(uintptr_t)(a * 8); }
void rue_sep_store(uint64_t a, uint64_t v) { *(uint64_t *)(uintptr_t)(a * 8) = v; }
void rue_sep_free(uint64_t a) { free((void *)(uintptr_t)(a * 8)); }
