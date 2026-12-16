#include <stdio.h>
volatile int nondet;
int main(void) {
  double d = nondet ? -1.0 : 100.0;
  /*@ check c: (int)d >= 0; */
  printf("v=%d\n", (int)d);
  return 0;
}
