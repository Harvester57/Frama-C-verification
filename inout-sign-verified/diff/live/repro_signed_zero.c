#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define DUMP() Frama_C_dump_each()
#else
#define DUMP() ((void)0)
#endif
volatile int nd = 1;
double w, t, r;
int main(void) {
  double a = nd ? 1.0 : -1.0;
  w = a * -0.0;
  t = a * -(-0.0);
  if (a > 0) {
    r = 1.0 / t;
    printf("r_positive=%d\n", r > 0);
    /*@ assert pos_inf: r > 0; */
  }
  return 0;
}
