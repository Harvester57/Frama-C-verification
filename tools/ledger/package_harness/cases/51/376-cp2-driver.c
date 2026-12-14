/* GH #376 driver, CP-2 (the issue's reproducer plus its dyadic control,
   with printf): -scf replaces a and b by a double constant that the
   printer writes with 12 significant digits. */
#include <stdio.h>

volatile double one = 1.0;

int main(void) {
  double a = 1.0 / 3.0;
  double b = a;
  double ref = one / 3.0;
  int eq = (b == ref);
  double h = 1.0 / 2.0;
  double hb = h;
  double href = one / 2.0;
  int eq_h = (hb == href);
  printf("b = %a ref = %a eq = %d\n", b, ref, eq);
  printf("hb = %a href = %a eq_h = %d\n", hb, href, eq_h);
  return eq;
}
