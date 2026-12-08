#include <stdio.h>
int cnt; double g(double x){ cnt++; return x; }
int main(void){
  double a = g(0.5) ?: g(3.0);
  double b = g(0.0) ?: g(3.0);
  double c = g(-0.0) ?: g(4.0);
  printf("%g %g %g %d\n", a, b, c, cnt);
  return 0;
}
