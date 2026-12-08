#include <assert.h>
#include <stdio.h>
int f(int x, int a) {
  int y;
  if (x > 0) y = a * a; else y = -1;
  return y;
}
int main(void) {
  int x = 0, a = 0; /* requires -1000 <= a <= 1000 holds */
  int r = f(x, a);
  printf("f(%d,%d) = %d\n", x, a, r);
  assert(r >= 0); /* mirrors ensures \result >= 0 */
  return 0;
}