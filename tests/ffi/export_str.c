#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* Defined by the Lee program: strings in, a `malloc`ed string out. */
char *lee_greet(const char *name, uint64_t times);
uint64_t lee_len(const char *s);

/* Calls back into Lee and returns the total length of the greetings. */
uint64_t lee_test_greet_len(uint64_t n) {
    char *g = lee_greet("C", n);
    uint64_t k = strlen(g) + lee_len(g);
    free(g);
    return k;
}
