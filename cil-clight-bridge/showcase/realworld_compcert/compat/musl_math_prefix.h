#ifndef REALWORLD_COMPCERT_MUSL_MATH_PREFIX_H
#define REALWORLD_COMPCERT_MUSL_MATH_PREFIX_H

/* Prefix header for compiling verbatim musl 1.2.5 math TUs cleanly with both
 * Frama-C and stock CompCert 3.18 without glibc <math.h> symbol conflicts.
 */

#include <stddef.h>
#include <stdint.h>
#include <float.h>
#include <math.h>

/* Avoid 80-bit/128-bit long double union definitions in musl's libm.h. */
#undef LDBL_MANT_DIG
#define LDBL_MANT_DIG 53
#undef LDBL_MAX_EXP
#define LDBL_MAX_EXP 1024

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

#endif /* REALWORLD_COMPCERT_MUSL_MATH_PREFIX_H */
