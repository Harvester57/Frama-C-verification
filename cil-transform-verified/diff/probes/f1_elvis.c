#include <stdio.h>
int n; int f(int v){ n++; return v; }
int main(void){
  int a = f(5) ?: f(9);
  int b = f(0) ?: f(9);
  int c = (f(0) ?: f(0)) ?: f(3);
  long long d = f(2) ?: 7LL;
  printf("%d %d %d %lld %d\n", a, b, c, d, n);
  return 0;
}
