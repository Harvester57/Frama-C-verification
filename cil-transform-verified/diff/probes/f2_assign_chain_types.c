#include <stdio.h>
int main(void){
  char c; int i; unsigned char u; long long l; float f;
  i = c = 300;
  l = u = -1;
  f = i = 16777217;
  double d = f = 0.1;
  _Bool b; int k = b = 256;
  printf("%d %d %lld %d %.9g %.17g %d %d\n", i, c, l, u, (double)f, d, b, k);
  return 0;
}
