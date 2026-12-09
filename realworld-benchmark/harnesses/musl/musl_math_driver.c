#include <stddef.h>
#include <stdint.h>
#include <float.h>
#include <math.h>
#include "__fc_builtin.h"

/* Declarations of musl math routines compiled as separate translation units */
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

/*@
  requires -10.0 <= x <= 10.0;
  assigns \nothing;
  ensures \result >= 0.0;
*/
static double abs_bounded(double x) {
  return (x < 0.0) ? -x : x;
}

int main(void) {
  double x = Frama_C_double_interval(-3.0, 3.0);
  double y = Frama_C_double_interval(0.25, 4.0);
  double sub = Frama_C_double_interval(-1e-310, 1e-310);
  double neg_zero = -0.0;
  double pos_zero = +0.0;
  int quo = 0;
  int ex = 0;
  double acc = 0.0;

  acc += musl_sin(x);
  acc += musl_cos(x);
  acc += musl_exp(Frama_C_double_interval(-2.0, 2.0));
  acc += musl_log(y);
  acc += musl_pow(y, Frama_C_double_interval(-2.0, 2.0));
  acc += musl_fma(x, y, sub);
  acc += musl_remquo(x, y, &quo);
  acc += musl_ldexp(sub, Frama_C_interval(-10, 10));
  acc += musl_sqrt(y);
  acc += musl_rint(x);
  acc += musl_floor(x);
  acc += musl_ceil(x);
  acc += musl_fmod(x, y);
  acc += musl_atan2(x, y);
  acc += musl_frexp(y, &ex);
  acc += musl_copysign(1.0, neg_zero) + musl_copysign(1.0, pos_zero);
  acc += musl_fabs(neg_zero) + abs_bounded(x);

  /* IEEE-754 edge cases: pow(NaN, 0.0) == 1.0, signed zero, subnormals */
  {
    volatile double nan_v = 0.0 / 0.0;
    double p0 = musl_pow(nan_v, 0.0);
    if (p0 == 1.0) {
      acc += 1.0;
    }
  }
  return (acc > 0.0) ? (quo + ex) : -(quo + ex);
}
