#include <stdio.h>
int main(void) {
  int r = 0;
  int y = 2;
L:
  r = 1;
  /*@ check c: \valid{L}(&y); */
  r = y;
  printf("r=%d\n", r);
  return 0;
}
