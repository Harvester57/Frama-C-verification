/* #166: IEEE 754 directed rounding of a value above the largest finite float /
   double. Under RTZ and RTN a positive overflow gives the largest finite
   number; under RTP a negative overflow gives the most negative finite number.
   volatile operands keep the conversions at run time, in the dynamic mode.
   The RNE line is a control: there the result is infinite. */
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdio.h>

#pragma STDC FENV_ACCESS ON

static void showf(const char *n, float r) {
  printf("%s=%a isinf=%d ==FLT_MAX=%d ==-FLT_MAX=%d\n", n, (double)r, isinf(r) != 0,
         r == FLT_MAX, r == -FLT_MAX);
}

int main(void) {
  volatile double big = 1e39, nbig = -1e39;
  volatile long double huge = 1e309L;
  float rtz, rtn, rtp, rne;
  double rtz64, rne64;
#ifdef __STDC_IEC_559__
  printf("__STDC_IEC_559__=%d\n", (int)__STDC_IEC_559__);
#endif
  printf("big=%a huge=%La DBL_MAX=%a FLT_MAX=%a\n", big, huge, DBL_MAX, (double)FLT_MAX);
  if (fesetround(FE_TOWARDZERO)) return 3;
  rtz = (float)big;
  rtz64 = (double)huge;
  if (fesetround(FE_DOWNWARD)) return 3;
  rtn = (float)big;
  if (fesetround(FE_UPWARD)) return 3;
  rtp = (float)nbig;
  if (fesetround(FE_TONEAREST)) return 3;
  rne = (float)big;
  rne64 = (double)huge;
  showf("round_float(ToZero,1e39)", rtz);
  showf("round_float(Down,1e39)", rtn);
  showf("round_float(Up,-1e39)", rtp);
  printf("round_double(ToZero,1e309)=%a isinf=%d ==DBL_MAX=%d\n", rtz64, isinf(rtz64) != 0, rtz64 == DBL_MAX);
  showf("control round_float(NearestEven,1e39)", rne);
  printf("control round_double(NearestEven,1e309)=%a isinf=%d\n", rne64, isinf(rne64) != 0);
  return 0;
}
