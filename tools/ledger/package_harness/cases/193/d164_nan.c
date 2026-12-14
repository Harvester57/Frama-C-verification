/* #164 (NaN widening): call nan_cast_not_nan of the WP input, included as is, with a quiet
   NaN taken from NAN (no arithmetic), which meets requires \is_NaN(x). The widening
   conversion of a NaN gives a NaN (C11 F.3), so ensures !\is_NaN(\result) is violated. */
#include <math.h>
#include <stdio.h>

#include "193-wp-cfloat-and-why3-float-soundness-and-crash-cfloat-conv.c"

int main(void) {
  volatile float x = NAN;
  double r;
#ifdef __STDC_IEC_559__
  printf("__STDC_IEC_559__=%d\n", (int)__STDC_IEC_559__);
#else
  printf("__STDC_IEC_559__ undefined\n");
#endif
  printf("requires: isnan(x)=%d\n", isnan(x) != 0);
  r = nan_cast_not_nan(x);
  printf("nan_cast_not_nan returned: isnan(result)=%d (ensures !\\is_NaN(\\result) violated: %d)\n",
         isnan(r) != 0, isnan(r) != 0);
  return 0;
}
