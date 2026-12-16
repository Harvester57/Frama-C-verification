#include <math.h>
#include <stdio.h>
int main(void) {
  volatile float x = NAN;
  printf("isnan=%d\n", isnan(x) != 0);
  return 0;
}
