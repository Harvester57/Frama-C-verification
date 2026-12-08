#include <stdio.h>
int main(void){
  double a = 0x1.fffffffffffffp1023, b = 0x1p-1074, c = 1e-320, d = 0x1.8p1;
  float e = 0x1.fffffep127f, f = 1.17549421e-38f, g = 3.4028235677973366e38f;
  double h = 0.30000000000000004441, k = 2.2250738585072011e-308;
  printf("%a %a %a %a\n", a, b, c, d);
  printf("%a %a %a\n", (double)e, (double)f, (double)g);
  printf("%a %a\n", h, k);
  return 0;
}
