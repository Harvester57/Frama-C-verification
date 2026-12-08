#include <stdio.h>
int main(void){
  double d = 0.1; float f = d; double back = f;
  long double ld = 1.0L / 3; double dd = ld;
  float g = 16777217; double h = 9007199254740993LL;
  unsigned long long u = 18446744073709549568.0;
  int i = -2.9; unsigned char c = 255.9;
  printf("%.17g %.17g %.9g %.17g %llu %d %d\n", back, dd, (double)g, h, u, i, c);
  return 0;
}
