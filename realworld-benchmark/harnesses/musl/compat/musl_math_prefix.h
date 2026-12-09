#ifndef REALWORLD_MUSL_MATH_PREFIX_H
#define REALWORLD_MUSL_MATH_PREFIX_H

/* Include Frama-C libc headers BEFORE macro renames so ACSL annotations in
   math.h (e.g. \pow) are not rewritten by C preprocessor macros. */
#include <stddef.h>
#include <stdint.h>
#include <float.h>
#include <math.h>

#ifndef weak_alias
#define weak_alias(old, new)
#endif
#ifndef hidden
#define hidden
#endif

double musl_sin(double);
double musl_cos(double);
double musl_exp(double);
double musl_log(double);
double musl_pow(double, double);
double musl_fma(double, double, double);
double musl_remquo(double, double, int *);
double musl_ldexp(double, int);
double musl_sqrt(double);
double musl_rint(double);
double musl_floor(double);
double musl_ceil(double);
double musl_fmod(double, double);
double musl_atan2(double, double);
double musl_scalbn(double, int);
double musl_copysign(double, double);
double musl_fabs(double);
double musl_frexp(double, int *);

#define sin musl_sin
#define cos musl_cos
#define exp musl_exp
#define log musl_log
#define pow musl_pow
#define fma musl_fma
#define remquo musl_remquo
#define ldexp musl_ldexp
#define sqrt musl_sqrt
#define rint musl_rint
#define floor musl_floor
#define ceil musl_ceil
#define fmod musl_fmod
#define atan2 musl_atan2
#define scalbn musl_scalbn
#define copysign musl_copysign
#define fabs musl_fabs
#define frexp musl_frexp

#endif /* REALWORLD_MUSL_MATH_PREFIX_H */
