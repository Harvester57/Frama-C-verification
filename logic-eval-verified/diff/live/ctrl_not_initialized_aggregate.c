#include <stdio.h>
volatile int nondet;
int main(void) {
  int b;
  int reached = 0;
  if (nondet) b = 2;
  /*@ assert a: !\initialized(&b); */
  reached = 1;
  printf("reached=%d\n", reached);
  return 0;
}
