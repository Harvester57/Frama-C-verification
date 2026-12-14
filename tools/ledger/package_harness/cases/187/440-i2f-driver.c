/* GH #440 driver (package 187, case i2f, item f): the package's global
   g = (float)18014399583223809LL and its read f = g, plus the same
   conversion of a non-const global n at run time, which only Eva's cast
   (Fval.cast_int_to_float) evaluates; each result is printed as an
   integer.  2^54 + 2^30 + 1 rounds once to 0x1.000002p+54f (C11
   6.3.1.4p2 with Annex F, round to nearest): fl = nl = 18014400656965632.
   Fc_float.of_integer rounds to binary64, then to binary32: 0x1p+54,
   that is 18014398509481984. */
#include <stdio.h>

float g = (float)18014399583223809LL;
long long n = 18014399583223809LL;

int main(void) {
  float f = g;
  float h = (float)n;
  long long fl = (long long)f;
  long long nl = (long long)h;
  printf("fl = %lld\n", fl);
  printf("nl = %lld\n", nl);
  return 0;
}
