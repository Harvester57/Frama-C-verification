#include <stdio.h>
int main(void) {
  int n = 5;
  int m = -1;
  int x = 0;
  /*@ check c1: \subset(x, (0 .. n)); */
  /*@ check c2: \subset((0 .. m), (10 .. 20)); */
  printf("n=%d m=%d x=%d\n", n, m, x);
  return 0;
}
