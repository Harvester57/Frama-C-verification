#include <stdio.h>
unsigned n; int f(int v){ n = n*3 + v; return v; }
int main(void){
  int a = f(1) && f(0) || f(2) && f(3);
  int b = (f(0) || f(0)) ? f(4) : (f(5), f(6));
  int c = !(f(7) && (f(0) || f(8)));
  printf("%d %d %d %u\n", a, b, c, n);
  return 0;
}
