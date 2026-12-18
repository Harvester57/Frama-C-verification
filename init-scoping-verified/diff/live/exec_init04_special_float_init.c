/* Concrete C99 witness for INIT-04 (#65): IEEE-754 float globals/formals may be NaN or Inf. */
#include <math.h>
#include <stdio.h>

double g;

static int entry(double x, int *out_a, int *out_b, int *out_c) {
  *out_a = isnan(x) != 0;
  *out_b = isinf(x) != 0;
  *out_c = isnan(g) != 0;
  return *out_a + *out_b + *out_c;
}

int main(void) {
  int a1 = 0, b1 = 0, c1 = 0;
  int a2 = 0, b2 = 0, c2 = 0;
  g = NAN;
  entry(NAN, &a1, &b1, &c1);
  entry(INFINITY, &a2, &b2, &c2);
  printf("nan_a=%d inf_b=%d nan_c=%d\n", a1, b2, c1);
  return 0;
}
