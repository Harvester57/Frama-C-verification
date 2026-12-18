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
  double x = 2.0;
  double y = Y_IN;
  double r = pow(x, y);
  SHOW(pow_finite_y, r);
  if (r == 1.0) {
    REACHED(pow_finite_zero_is_one);
  }
  double one = X_IN;
  double r2 = pow(one, x);
  SHOW(pow_x_finite, r2);
  if (r2 == 1.0) {
    REACHED(pow_one_finite_is_one);
  }
  return 0;
}
