#include <math.h>
#include <stdio.h>

int main(void) {
  volatile double z = 0.0;
  double x = z / z;
  int cond = ((!(x < 1.0)) == 1);
  printf("isnan=%d cond=%d\n", isnan(x) != 0, cond);
  return 0;
}
