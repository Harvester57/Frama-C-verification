#include <stdio.h>
int main(void){
  float f = 16777216.0f; f += 1; printf("%.1f ", f);
  float g = 16777216.0f; g += 1.0; printf("%.1f ", g);
  float h = 0.1f; h += 0.2; printf("%.9g ", h);
  float k = 0.1f; k = k + 0.2f; printf("%.9g ", k);
  float m = 1e30f; m *= 1e10; printf("%g ", m);
  double d = 1e308; d *= 0.5; printf("%g ", d);
  float q = 3.0f; q /= 7; printf("%.9g ", q);
  float w = 16777215.0f; w++; w++; printf("%.1f\n", w);
  return 0;
}
