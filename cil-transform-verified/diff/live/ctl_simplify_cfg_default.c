/* ctl_simplify_cfg_default (#245 control): default as the first label of
   its statement (default: case 1:), the same dispatch under -simplify-cfg. */
#include <stdio.h>
volatile int v = 0;
int f(int x) {
  int r = 0;
  switch (x) {
  default:
  case 1:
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
