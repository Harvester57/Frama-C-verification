#include <stdio.h>
int main(void) {
  float f = 1.00000005960464477539062500000000001f;
  float h = 1.000000059604644775390625f;
  printf("f_gt_h=%d\n", f > h ? 1 : 0);
  return 0;
}
