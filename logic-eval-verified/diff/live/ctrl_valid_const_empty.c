#include <stdio.h>
int main(void) {
  int x = 0;
  int *p = &x;
  /*@ check c1: \valid(p + (1 .. 0)); */
  printf("x=%d\n", *p);
  return 0;
}
