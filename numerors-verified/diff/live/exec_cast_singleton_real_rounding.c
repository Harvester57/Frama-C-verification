#include <stdio.h>
int main(void) {
  float f = 0.1f;
  double d = (double)f;
  double g = d - 0.09375;
  float h = (float)g;
  double err = (double)h - 0.00625;
  printf("err_gt_1e9=%d\n", err > 1e-9 ? 1 : 0);
  return 0;
}
