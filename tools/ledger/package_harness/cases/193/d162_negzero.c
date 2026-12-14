/* #162: run the two functions of the reproducer and print their results.
   ensures \is_plus_infinity(\result) is proved by WP for both. */
#include <math.h>
#include <stdio.h>

float div_neg_zero(void) {
  return 1.0f / (-0.0f);
}

float mul_neg_zero(void) {
  return 1.0f / ((-1.0f) * 0.0f);
}

static void show(const char *n, float r) {
  printf("%s=%a isinf=%d signbit=%d is_plus_infinity=%d is_minus_infinity=%d\n", n, r,
         isinf(r) != 0, signbit(r) != 0, isinf(r) && !signbit(r), isinf(r) && signbit(r));
}

int main(void) {
#ifdef __STDC_IEC_559__
  printf("__STDC_IEC_559__=%d\n", (int)__STDC_IEC_559__);
#else
  printf("__STDC_IEC_559__ undefined\n");
#endif
  show("div_neg_zero", div_neg_zero());
  show("mul_neg_zero", mul_neg_zero());
  return 0;
}
