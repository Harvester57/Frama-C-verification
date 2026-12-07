/* bug_pow_nan_special_values (#106): pow(NaN, +-0) = 1 and pow(+1, NaN) = 1
   (C99 F.9.4.4).  Analyse with -warn-special-float none. */
#include <math.h>
#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define REACHED(name) Frama_C_show_each_##name(0)
#define SHOW(name, v) Frama_C_show_each_##name(v)
#define Y_IN Frama_C_double_interval(0.0, 1.0)
#define X_IN Frama_C_double_interval(0.5, 1.0)
#else
#define REACHED(name) printf("REACHED " #name "\n")
#define SHOW(name, v) printf(#name " %a\n", (v))
static volatile double vy = 0.0, vx = 1.0;
#define Y_IN vy
#define X_IN vx
#endif

int main(void)
{
  double x = NAN;
  double y = Y_IN;
  double r = pow(x, y);
  SHOW(pow_nan_y, r);
  if (r == 1.0) {
    REACHED(pow_nan_zero_is_one);
  }
  double one = X_IN;
  double r2 = pow(one, x);
  SHOW(pow_x_nan, r2);
  if (r2 == 1.0) {
    REACHED(pow_one_nan_is_one);
  }
  return 0;
}
