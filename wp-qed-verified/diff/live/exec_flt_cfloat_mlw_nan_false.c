#include <math.h>
#include <stdio.h>
int main(void) {
  volatile float x = NAN;
  double d = (double)x;
  printf("in_nan=%d out_nan=%d\n", isnan(x) != 0, isnan(d) != 0);
  return 0;
}
