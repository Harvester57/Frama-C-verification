#include <stdio.h>
int main(void){
  double a = 1e308 * 10.0 / 10.0;
  float b = 1e20f * 1e20f / 1e20f;
  double c = 0.1 + 0.2 - 0.3;
  float d = 0.1f + 0.2f;
  double e = (float)0.1 + (double)0.2f;
  int f = (int)(0.1 + 0.7) * 10, g = (int)((0.1 + 0.7) * 10);
  printf("%g %g %.17g %.9g %.17g %d %d\n", a, (double)b, c, (double)d, e, f, g);
  return 0;
}
