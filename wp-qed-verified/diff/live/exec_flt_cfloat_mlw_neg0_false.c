#include <math.h>
#include <stdio.h>
int main(void) {
  volatile float x = -0.0f;
  volatile float y = 0.0f;
  double dx = (double)x;
  double dy = (double)y;
  printf("eq=%d sdx=%d sdy=%d\n", dx == dy, signbit(dx) != 0, signbit(dy) != 0);
  return 0;
}
