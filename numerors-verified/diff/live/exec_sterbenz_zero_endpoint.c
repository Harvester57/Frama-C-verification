#include <stdio.h>
int main(void) {
  volatile double l = 4.0;
  volatile double r = 1e-20;
  double d = l - r;
  printf("d_eq_4=%d\n", d == 4.0 ? 1 : 0);
  return 0;
}
