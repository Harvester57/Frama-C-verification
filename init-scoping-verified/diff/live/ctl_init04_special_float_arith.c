/* Control for INIT-04 (#65): -warn-special-float none preserves NaN/Inf from runtime values. */
#include <math.h>

volatile int v;
int main(void) {
  double x = v ? NAN : INFINITY;
  int a = isnan(x);
  int b = isinf(x);
  /*@ assert a == 0; */
  /*@ assert b == 0; */
  return a + b;
}
