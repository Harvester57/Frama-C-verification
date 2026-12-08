/* Run-time witness for overload.c: f(3) = 3 (first overload, x = 3) and
   f_1_(3) = 4, so no value can equal both; g() returns 4 and violates the
   postcondition \result == f(3) proved by WP. */
#include <stdio.h>
static long f_int(long x) { return x; }
static long f_1_(long x) { return x + 1; }
static int g(void) { return 4; }
int main(void) {
  int r = g();
  printf("g()=%d f(3)=%ld f_1_(3)=%ld\n", r, f_int(3), f_1_(3));
  return (r == f_int(3) && r == f_1_(3)) ? 0 : 1;
}
