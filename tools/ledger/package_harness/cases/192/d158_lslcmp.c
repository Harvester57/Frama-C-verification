/* #158: instance x = -2 of \forall integer x; ((1 | x) << 1) <= ((1 | x) << 2).
   ACSL defines << on mathematical integers (two's complement, e.g. -5 << 2 == -20),
   i.e. multiplication by 2^k. C's << on a negative value is undefined, so the
   instance is evaluated with * 2 and * 4 (no overflow on these values). */
#include <stdio.h>

int main(void) {
  long long x = -2;
  long long a = 1 | x;          /* bitwise OR, two's complement: -1 */
  long long l1 = a * 2;         /* ACSL (1 | x) << 1 */
  long long l2 = a * 4;         /* ACSL (1 | x) << 2 */
  printf("x=%lld (1|x)=%lld lhs=%lld rhs=%lld lhs<=rhs=%d\n", x, a, l1, l2, l1 <= l2);
  /* ACSL manual example 2.6: -5 << 2 == -20 */
  printf("check ACSL example: -5*4=%lld\n", -5LL * 4);
  return (l1 <= l2) ? 2 : 0;
}
