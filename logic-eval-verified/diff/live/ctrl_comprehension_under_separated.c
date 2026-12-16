#include <stdio.h>
int x;
int y;
int main(void) {
  int c = 1;
  /*@ check c: \separated({ &y | integer i; c != 0 }, &x); */
  printf("c=%d\n", c);
  return 0;
}
