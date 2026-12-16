#include <stdio.h>
volatile int nondet;
int main(void) {
  int x = nondet ? 1 : 0;
  /*@ assert a: !(\exists integer i; x == 1); */
  /*@ check c: x == 0; */
  /*@ check wrong: x == 1; */
  printf("x=%d\n", x);
  return 0;
}
