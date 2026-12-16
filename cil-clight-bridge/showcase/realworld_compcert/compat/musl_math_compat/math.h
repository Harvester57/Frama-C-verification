#ifndef REALWORLD_COMPCERT_MUSL_MATH_H
#define REALWORLD_COMPCERT_MUSL_MATH_H

/* Clean ISO C99 math.h shim for compiling verbatim musl 1.2.5 math TUs
 * under both Frama-C and stock CompCert 3.18 without glibc's conflicting
 * internal `double __sin(double)` or `long double` helper declarations.
 */

#include <stdint.h>

typedef float float_t;
typedef double double_t;

#define FP_NAN       0
#define FP_INFINITE  1
#define FP_ZERO      2
#define FP_SUBNORMAL 3
#define FP_NORMAL    4

#define HUGE_VAL  (1.0 / 0.0)
#define HUGE_VALF (1.0f / 0.0f)
#define INFINITY  (1.0f / 0.0f)
#define NAN       (0.0f / 0.0f)

#define MATH_ERRNO     1
#define MATH_ERREXCEPT 2
#define math_errhandling 2

static inline int __fc_cc_fpclassify_d(double x) {
    union { double f; uint64_t i; } u;
    uint64_t e;
    u.f = x;
    e = (u.i >> 52) & 0x7FFULL;
    if (e == 0) {
        return (u.i << 1) == 0 ? FP_ZERO : FP_SUBNORMAL;
    }
    if (e == 0x7FFULL) {
        return (u.i << 12) == 0 ? FP_INFINITE : FP_NAN;
    }
    return FP_NORMAL;
}

static inline int __fc_cc_fpclassify_f(float x) {
    union { float f; uint32_t i; } u;
    uint32_t e;
    u.f = x;
    e = (u.i >> 23) & 0xFFU;
    if (e == 0) {
        return (u.i << 1) == 0 ? FP_ZERO : FP_SUBNORMAL;
    }
    if (e == 0xFFU) {
        return (u.i << 9) == 0 ? FP_INFINITE : FP_NAN;
    }
    return FP_NORMAL;
}

static inline int __fc_cc_signbit_d(double x) {
    union { double f; uint64_t i; } u;
    u.f = x;
    return (int)(u.i >> 63);
}

static inline int __fc_cc_signbit_f(float x) {
    union { float f; uint32_t i; } u;
    u.f = x;
    return (int)(u.i >> 31);
}

#define fpclassify(x) (sizeof(x) == sizeof(float) ? __fc_cc_fpclassify_f((float)(x)) : __fc_cc_fpclassify_d((double)(x)))
#define isinf(x)      (fpclassify(x) == FP_INFINITE)
#define isnan(x)      (fpclassify(x) == FP_NAN)
#define isfinite(x)   ((fpclassify(x) != FP_NAN) && (fpclassify(x) != FP_INFINITE))
#define isnormal(x)   (fpclassify(x) == FP_NORMAL)
#define signbit(x)    (sizeof(x) == sizeof(float) ? __fc_cc_signbit_f((float)(x)) : __fc_cc_signbit_d((double)(x)))

double sin(double);
double cos(double);
double exp(double);
double log(double);
double pow(double, double);
double remquo(double, double, int *);
double ldexp(double, int);
double sqrt(double);
double rint(double);
double floor(double);
double ceil(double);
double fmod(double, double);
double atan2(double, double);
double scalbn(double, int);
double copysign(double, double);
double fabs(double);
double frexp(double, int *);
float frexpf(float, int *);

#endif /* REALWORLD_COMPCERT_MUSL_MATH_H */
