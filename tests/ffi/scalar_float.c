#include <math.h>
#include <stdint.h>

double lee_test_fma(double a, uint64_t k, double b) { return a * (double)k + b; }
uint64_t lee_test_floor(double x) { return (uint64_t)floor(x); }
double lee_test_half(double x) { return x / 2.0; }
