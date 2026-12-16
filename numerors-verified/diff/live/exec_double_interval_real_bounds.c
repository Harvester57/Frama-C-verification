#include <stdio.h>
int main(void) {
  float f = 0.1f;
  double b = (double)f;
  printf("b_gt_0p1=%d\n", b > 0.1 ? 1 : 0);
  return 0;
}
