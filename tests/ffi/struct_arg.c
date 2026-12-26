#include <stdint.h>

/* The C structures with the Lee structures' fields, in order. */
struct point { uint32_t x; uint32_t y; };
struct mixed { uint8_t tag; uint64_t big; uint16_t small; uint8_t flag; };

uint64_t lee_test_manhattan(const struct point *a, const struct point *b) {
    uint64_t dx = a->x > b->x ? a->x - b->x : b->x - a->x;
    uint64_t dy = a->y > b->y ? a->y - b->y : b->y - a->y;
    return dx + dy;
}

/* Checks the layout: padding after `tag` and at the end. */
uint64_t lee_test_mixed(const struct mixed *m, uint64_t k) {
    return (uint64_t)m->tag * 1000000 + m->big * 100 + m->small * 10 + m->flag + k
        + (sizeof(struct mixed) == 24 ? 0 : 999999999);
}
