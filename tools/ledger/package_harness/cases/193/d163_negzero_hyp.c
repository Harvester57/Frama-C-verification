/* #163: the hypotheses of neg_zero_through_real hold for x = -0.0f, y = +0.0f:
   x == 0.0f, \sign(x) == \Negative, y == 0.0f, \sign(y) == \Positive.
   Both are finite floats, inside the range of ACSL float quantification. */
#include <math.h>
#include <stdio.h>

int main(void) {
  volatile float x = -0.0f, y = 0.0f;
  printf("x=%a y=%a\n", (double)x, (double)y);
  printf("x==0.0f:%d signbit(x):%d isfinite(x):%d\n", x == 0.0f, signbit(x) != 0, isfinite(x) != 0);
  printf("y==0.0f:%d signbit(y):%d isfinite(y):%d\n", y == 0.0f, signbit(y) != 0, isfinite(y) != 0);
  printf("hypotheses hold: %d\n", x == 0.0f && signbit(x) && y == 0.0f && !signbit(y));
  return 0;
}
