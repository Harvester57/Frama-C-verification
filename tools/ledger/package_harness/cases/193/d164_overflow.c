/* #164 (overflow gap): call overflow_gap_false of the WP input, included as is, with
   d = 0x1.fffffe8p127, which meets both requires (FLT_MAX < d < FLT_MAX + 2^103; the two
   bounds are printed in the decimal text of the annotation). Under round-to-nearest the
   narrowing conversion gives the finite FLT_MAX, and the function returns, so
   ensures \false is violated. */
#include <float.h>
#include <math.h>
#include <stdio.h>

#include "193-wp-cfloat-and-why3-float-soundness-and-crash-cfloat-conv.c"

int main(void) {
  volatile double d = 0x1.fffffe8p127;
  double lo = (double)FLT_MAX, hi = 0x1.ffffffp127;
  float r;
#ifdef __STDC_IEC_559__
  printf("__STDC_IEC_559__=%d\n", (int)__STDC_IEC_559__);
#else
  printf("__STDC_IEC_559__ undefined\n");
#endif
  printf("lo=%.1f hi=%.1f\n", lo, hi);
  printf("requires: d=%a lo<d=%d d<hi=%d\n", d, lo < d, d < hi);
  r = overflow_gap_false(d);
  printf("r=(float)d=%a isfinite=%d isinf=%d r==FLT_MAX=%d\n", (double)r, isfinite(r) != 0,
         isinf(r) != 0, r == FLT_MAX);
  printf("overflow_gap_false returned normally (ensures \\false violated)\n");
  return 0;
}
