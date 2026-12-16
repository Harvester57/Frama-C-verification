#include <stdio.h>
int main(void) {
  long long x = -2;
  long long a = 1 | x;
  long long lhs = a * 2;
  long long rhs = a * 4;
  printf("x=%lld a=%lld lhs=%lld rhs=%lld le=%d\n", x, a, lhs, rhs, lhs <= rhs);
  return 0;
}
