#include <float.h>
#include <math.h>
#include <stdio.h>
int main(void) {
  volatile double d = 0x1.fffffe8p127;
  float r = (float)d;
  printf("gt_max=%d finite=%d isinf=%d\n", d > (double)FLT_MAX, isfinite(r) != 0, isinf(r) != 0);
  return 0;
}
