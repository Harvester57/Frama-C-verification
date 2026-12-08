/* ctl_simplify_cfg_default (#245 control): default as the first label of
   its statement (default: case 1:), the same dispatch under -simplify-cfg. */
#include <stdio.h>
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
  int r = f(2);
  /*@ assert r == 10; */
  printf("%d %d %d\n", f(1), r, f(3));
  return 0;
}
