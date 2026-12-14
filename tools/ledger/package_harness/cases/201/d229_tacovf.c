/* #229 / package 201: instances of the false lemmas, and f of the issue.
   ACSL: a logic cast to an integral type is the value congruent modulo 2^(8*sizeof).
   In C, (unsigned long long)(-1) is defined (6.3.1.3p2); (signed char)(-129) is
   implementation-defined (6.3.1.3p3), reduction modulo 2^8 in gcc and clang. */
#include <stdio.h>

signed char f(int x) { return (signed char)x; }

int main(void) {
  long long v = -1;
  unsigned long long u = (unsigned long long)v;
  printf("bad_u64 at v=-1: (unsigned long long)v=%llu, < 100: %d\n", u, u < 100);
  int w = -129;
  signed char s = (signed char)w;
  printf("bad_s8 at v=-129: (signed char)v=%d, < -128: %d\n", s, s < -128);
  signed char r = f(-129);
  printf("f(-129)=%d post(\\result < -128)=%d\n", r, r < -128);
  return 0;
}
