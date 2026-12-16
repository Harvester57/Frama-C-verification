#include <math.h>
#include <stdio.h>
int main(void) {
  volatile float x = -0.0f;
  volatile float y = 0.0f;
  int hyp = (x == 0.0f && signbit(x) && y == 0.0f && !signbit(y) && isfinite(x) && isfinite(y));
  printf("hyp=%d\n", hyp);
  return 0;
}
