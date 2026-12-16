#include <stdio.h>
int main(void) {
  volatile double one = 1.0;
  volatile double b = 1e16;
  double a = b + one;
  int r = 0;
  if (a != b) r = 1; else r = 2;
  printf("r=%d\n", r);
  return 0;
}
