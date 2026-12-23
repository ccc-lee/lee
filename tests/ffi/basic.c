#include <stdint.h>
#include <stdbool.h>

uint64_t rue_test_mix(uint64_t a, uint64_t b) { return a * 3 + b; }

uint32_t rue_test_rotl32(uint32_t x, uint32_t k) {
    k &= 31;
    return k ? (x << k) | (x >> (32 - k)) : x;
}

bool rue_test_is_even(uint8_t x) { return (x & 1) == 0; }
