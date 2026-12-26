#ifndef LEE_FREE_MATH_H
#define LEE_FREE_MATH_H
#define HUGE_VAL __builtin_huge_val()
#define INFINITY __builtin_inff()
#define NAN __builtin_nanf("")
#define isnan(x) __builtin_isnan(x)
#define isinf(x) __builtin_isinf(x)
#define isfinite(x) __builtin_isfinite(x)
#define signbit(x) __builtin_signbit(x)
#define M_PI 3.14159265358979323846
double sqrt(double), cbrt(double), floor(double), ceil(double), trunc(double),
    round(double), fabs(double), fmod(double, double), exp(double), exp2(double),
    log(double), log2(double), log10(double), pow(double, double), sin(double),
    cos(double), tan(double), asin(double), acos(double), atan(double),
    atan2(double, double), sinh(double), cosh(double), tanh(double),
    ldexp(double, int), frexp(double, int *), hypot(double, double), fmin(double, double),
    fmax(double, double);
#endif
