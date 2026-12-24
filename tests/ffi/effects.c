#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Strings in and out. */
uint64_t lee_test_strlen(const char *s) { return strlen(s); }

const char *lee_test_greet(const char *name) {
    static char buf[64];
    snprintf(buf, sizeof buf, "hello, %s", name);
    return buf;
}

/* An effect: state that changes from call to call. */
static uint64_t counter;
uint64_t lee_test_next(void) { return ++counter; }

/* Output from C, between Lee's lines. */
void lee_test_say(const char *s) { printf("C says %s\n", s); }

/* Memory behind an opaque pointer. */
uint64_t *lee_test_alloc(uint64_t n) { return calloc(n, sizeof(uint64_t)); }
void lee_test_store(uint64_t *p, uint64_t i, uint64_t v) { p[i] = v; }
uint64_t lee_test_load(uint64_t *p, uint64_t i) { return p[i]; }
void lee_test_free(uint64_t *p) { free(p); }
