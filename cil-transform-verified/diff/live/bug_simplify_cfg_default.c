/* bug_simplify_cfg_default (#245): -simplify-cfg dispatches to default
   before the later cases when default is not the first label of its
   statement (case 1: default:), so f(2) returns 10 instead of 20; Eva
   validates the false assertion r == 10 and misses the division by zero. */
#include <stdio.h>
volatile int v = 0;
int f(int x) {
  int r = 0;
  switch (x) {
  case 1:
  default:
    r = 10;
    break;
  case 2:
    r = 20;
    break;
  }
  return r;
}
int main(void) {
  int r = f(2), z = 0;
  if (v) z = 100 / (r - 20); /* never executed: r == 20 natively */
  /*@ assert r == 10; */
  printf("%d %d %d %d\n", f(1), r, f(3), z);
  return 0;
}
