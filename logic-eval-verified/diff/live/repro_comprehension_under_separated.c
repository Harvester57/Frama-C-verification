#include <stdio.h>
volatile int nondet;
int x;
int main(void) {
  int c = nondet;
  /*@ check c: \separated({ &x | integer i; c != 0 }, &x); */
  /*@ check wrong: !\separated({ &x | integer i; c != 0 }, &x); */
  printf("c=%d\n", c);
  return 0;
}
