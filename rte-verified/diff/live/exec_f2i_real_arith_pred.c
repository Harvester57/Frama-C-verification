#include <math.h>
#include <stdio.h>
int main(void) {
  volatile float a = 2147483520.0f;
  float s = a + 64.0f;
  volatile double d = 9223372036854774784.0;
  double t = d + 512.0;
  int fin32 = isfinite(s) != 0;
  int ovf32 = (s >= 2147483648.0f);
  int ovf64 = (t >= 9223372036854775808.0);
  printf("fin32=%d ovf32=%d ovf64=%d\n", fin32, ovf32, ovf64);
  return 0;
}
