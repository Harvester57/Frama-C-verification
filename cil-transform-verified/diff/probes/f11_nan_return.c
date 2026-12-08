#include <stdio.h>
#include <math.h>
double mk(double z){ return z / z; }
float addf(float a, float b){ return a + b; }
int main(void){
  double n = mk(0.0);
  float big = addf(3e38f, 3e38f);
  printf("%d %d %d\n", n != n, isinf(big) != 0, big > 0);
  return 0;
}
