#include <stdio.h>
volatile int nondet;
int main(void) {
  double d = nondet ? 0.0 : 3e9;
  long long t = (long long)d;
  int w = (int)(t - 4294967296LL);
  /*@ check c: (int)d >= 0; */
  printf("trunc=%lld wrapped=%d\n", t, w);
  return 0;
}
