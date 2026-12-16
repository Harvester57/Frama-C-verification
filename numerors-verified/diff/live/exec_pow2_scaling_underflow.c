#include <stdio.h>
int main(void) {
  double p = 0.5;
  double t;
  p = p * p; p = p * p; p = p * p; p = p * p; p = p * p;
  t = p;
  p = p * p; p = p * p; p = p * p; p = p * p; p = p * p;
  double q = p * t;
  q = q * 0.25; q = q * 0.25; q = q * 0.25;
  q = q * 0.25; q = q * 0.25; q = q * 0.25;
  q = q * 0.25; q = q * 0.25; q = q * 0.25;
  double y = q * 0.5;
  double m = 2.0;
  m = m * m; m = m * m; m = m * m; m = m * m; m = m * m;
  double big = m;
  m = m * m; m = m * m; m = m * m; m = m * m;
  double w = y * m;
  w = w * m;
  w = w * big;
  printf("w=%.1f\n", w);
  return 0;
}
