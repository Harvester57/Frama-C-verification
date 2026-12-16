#include <stdio.h>
int main(void) {
  /*@ check c: \forall integer i; i == 0.5 ==> i + 1 > 0; */
  printf("ok\n");
  return 0;
}
