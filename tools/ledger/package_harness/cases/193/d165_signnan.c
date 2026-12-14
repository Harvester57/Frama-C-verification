/* #165: call f of the WP input, included as is, with a quiet NaN taken from NAN (no
   arithmetic), which meets requires \is_NaN(x). f has no C statement and returns, so
   ensures \false is violated. */
#include <math.h>
#include <stdio.h>

#include "193-wp-cfloat-and-why3-float-soundness-and-crash-sign-nan.c"

int main(void) {
  volatile float x = NAN;
#ifdef __STDC_IEC_559__
  printf("__STDC_IEC_559__=%d\n", (int)__STDC_IEC_559__);
#else
  printf("__STDC_IEC_559__ undefined\n");
#endif
  printf("requires: isnan(x)=%d signbit(x)=%d\n", isnan(x) != 0, signbit(x) != 0);
  f(x);
  printf("f returned normally (ensures \\false violated)\n");
  return 0;
}
