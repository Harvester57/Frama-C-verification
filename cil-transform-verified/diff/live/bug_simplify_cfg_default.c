/* bug_simplify_cfg_default (#245): -simplify-cfg dispatches to default
   before the later cases when default is not the first label of its
   statement (case 1: default:), so f(2) returns 10 instead of 20. */
#include <stdio.h>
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
  int r = f(2);
  /*@ assert r == 10; */
  printf("%d %d %d\n", f(1), r, f(3));
  return 0;
}
