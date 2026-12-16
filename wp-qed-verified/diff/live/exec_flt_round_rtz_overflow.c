#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdio.h>
int main(void) {
  volatile double big = 340282366920938463463374607431768211456.0;
  fesetround(FE_TOWARDZERO);
  float r = (float)big;
  fesetround(FE_TONEAREST);
  printf("finite=%d eq_flt_max=%d\n", isfinite(r) != 0, r == FLT_MAX);
  return 0;
}
