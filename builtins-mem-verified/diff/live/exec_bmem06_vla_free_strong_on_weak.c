/* Concrete C99 witness for BMEM-06 (#54): main's VLA survives helper(n)'s VLA exit. */
#include <stdio.h>

int outer_val = 0;

int helper(int n) {
  int v[n];
  v[0] = 99;
  return v[0];
}

int main(void) {
  int n = 2;
  int v[n];
  v[0] = 42;
  int h = helper(n);
  outer_val = v[0] + h;
  printf("outer_val=%d\n", outer_val);
  return 0;
}
