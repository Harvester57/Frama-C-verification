#include <stdio.h>
volatile int nondet;
/*@ assigns \result \from a, b;
    behavior never:
      assumes a != b;
      ensures \result == 1; */
int f(int a, int b) {
  (void)a;
  (void)b;
  return 0;
}
int main(void) {
  int a = nondet;
  int b = a;
  int r = f(a, b);
  printf("r=%d\n", r);
  return 0;
}
