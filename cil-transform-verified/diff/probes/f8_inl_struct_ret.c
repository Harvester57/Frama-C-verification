#include <stdio.h>
struct S { int a; long long b; };
struct S f(int v){ struct S s; s.a = v; s.b = (long long)v << 33; if (v > 5) return s; s.a = -v; return s; }
int main(void){
  struct S x = f(3), y = f(9);
  printf("%d %lld %d %lld %d\n", x.a, x.b, y.a, y.b, f(7).a);
  return 0;
}
