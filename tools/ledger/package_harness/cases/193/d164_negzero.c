/* #164 (signed zero): call neg_zero_cast_false of the WP input, included as is, with
   x = -0.0f and y = +0.0f, which meet both requires (x == 0.0f, \sign(x) == \Negative,
   y == 0.0f, \sign(y) == \Positive). The two widening conversions keep the signs, so both
   assertions of the body hold, and the function returns: ensures \false is violated. */
#include <math.h>
#include <stdio.h>

#include "193-wp-cfloat-and-why3-float-soundness-and-crash-cfloat-conv.c"

int main(void) {
  volatile float x = -0.0f, y = 0.0f;
  double dx = (double)x, dy = (double)y;
#ifdef __STDC_IEC_559__
  printf("__STDC_IEC_559__=%d\n", (int)__STDC_IEC_559__);
#else
  printf("__STDC_IEC_559__ undefined\n");
#endif
  printf("x=%a y=%a\n", (double)x, (double)y);
  printf("requires: x==0.0f=%d signbit(x)=%d y==0.0f=%d signbit(y)=%d\n", x == 0.0f,
         signbit(x) != 0, y == 0.0f, signbit(y) != 0);
  printf("asserts: x==y=%d signbit((double)x)=%d signbit((double)y)=%d\n", x == y,
         signbit(dx) != 0, signbit(dy) != 0);
  neg_zero_cast_false(x, y);
  printf("neg_zero_cast_false returned normally (ensures \\false violated)\n");
  return 0;
}
