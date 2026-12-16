#include <math.h>
#include <stdio.h>
int main(void) {
  volatile double a = 1.000001;
  volatile double b = 1.0;
  double x = a - b;
  double s = sqrt(x);
  double err = s - 0.001;
  printf("err_lt_neg1e14=%d\n", err < -1e-14 ? 1 : 0);
  return 0;
}
