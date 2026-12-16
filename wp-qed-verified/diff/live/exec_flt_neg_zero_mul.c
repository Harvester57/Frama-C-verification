#include <math.h>
#include <stdio.h>
int main(void) {
  volatile float a = -1.0f;
  volatile float b = 0.0f;
  float r = 1.0f / (a * b);
  printf("isinf=%d signbit=%d\n", isinf(r) != 0, signbit(r) != 0);
  return 0;
}
