#include <float.h>
#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#endif

volatile double vx = 1e305;

int main(void) {
  setvbuf(stdout, NULL, _IONBF, 0);
#ifdef __FRAMAC__
  double x = Frama_C_double_interval(1e305, 1e306);
#else
  double x = vx;
#endif
  double m = DBL_MAX;
  int i = 0;
#ifdef __FRAMAC__
  Frama_C_show_each_before(x, m);
#endif
  if (x < m) {
#ifdef __FRAMAC__
    Frama_C_show_each_then(x, m);
#endif
    i = 2;
  }
#ifdef __FRAMAC__
  Frama_C_show_each_i(i);
#endif
  printf("x=%a m=%a (x < m)=%d i=%d\n", x, m, x < m, i);
  return 0;
}
