#include <stdio.h>
#define MAX(a,b) ({ __typeof__(a) _a = (a); __typeof__(b) _b = (b); _a > _b ? _a : _b; })
int cnt; int f(int v){ cnt++; return v; }
int main(void){
  int m = MAX(f(3), f(7));
  unsigned u = MAX(-1, 2u);
  double d = MAX(2.5, f(2));
  printf("%d %u %g %d\n", m, u, d, cnt);
  return 0;
}
