#include <stdio.h>
int main(void) {
  int x = 0;
  /*@*/ x = 1; /* end */
  printf("x=%d\n", x);
  return x;
}
