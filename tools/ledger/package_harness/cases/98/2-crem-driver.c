/* GH #2 (package 98, case c_rem): Int_interval.c_rem returns Bottom for a
   divisor interval [min..0] with min < 0. E-ACSL types the term
   (x % y) * 3000000 of assertion 'target' with Ival.c_rem: the loop variable
   y of -1000000 <= y < 0 gets the interval [-1000000..0], c_rem returns
   Bottom, and the product is computed in 32-bit arithmetic, which wraps.
   'target' is false: for x == 1000000000 and y < 0, x % y >= 0 (C11 6.5.5p6),
   so no product is negative. Assertion 'target' is the package case
   verbatim. Assertion 'control' has the same shape over -1000000 <= y < -1,
   whose loop interval [-1000000..-1] does not end at 0, and is just as false;
   the same monitor evaluates it when given an argument. The native run
   computes every product in long long. */
#include <stdio.h>

int main(int argc, char **argv) {
  (void)argv;
  int x = 1000000000;
  if (argc < 2) {
    /*@ assert target: \exists integer y; -1000000 <= y < 0 && (x % y) * 3000000 < 0; */
    printf("after assertion target over -1000000 <= y < 0\n");
    fflush(stdout);
  } else {
    printf("before assertion control over -1000000 <= y < -1\n");
    fflush(stdout);
    /*@ assert control: \exists integer y; -1000000 <= y < -1 && (x % y) * 3000000 < 0; */
    printf("after assertion control\n");
    fflush(stdout);
  }
  long long negative = 0, least = 0;
  int first = 1;
  for (int y = -1000000; y < 0; y++) {
    long long p = (long long)(x % y) * 3000000LL;
    if (p < 0) negative++;
    if (first || p < least) {
      least = p;
      first = 0;
    }
  }
  printf("x=%d: y in [-1000000, -1] with (x %% y) * 3000000 < 0: %lld, least product %lld\n",
         x, negative, least);
  printf("end of main\n");
  return 0;
}
