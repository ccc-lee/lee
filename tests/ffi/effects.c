#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Strings in and out. */
uint64_t rue_test_strlen(const char *s) { return strlen(s); }

const char *rue_test_greet(const char *name) {
    static char buf[64];
    snprintf(buf, sizeof buf, "hello, %s", name);
    return buf;
}

/* An effect: state that changes from call to call. */
static uint64_t counter;
uint64_t rue_test_next(void) { return ++counter; }

/* Output from C, between Rue's lines. */
void rue_test_say(const char *s) { printf("C says %s\n", s); }

/* Memory behind an opaque pointer. */
uint64_t *rue_test_alloc(uint64_t n) { return calloc(n, sizeof(uint64_t)); }
void rue_test_store(uint64_t *p, uint64_t i, uint64_t v) { p[i] = v; }
uint64_t rue_test_load(uint64_t *p, uint64_t i) { return p[i]; }
void rue_test_free(uint64_t *p) { free(p); }
