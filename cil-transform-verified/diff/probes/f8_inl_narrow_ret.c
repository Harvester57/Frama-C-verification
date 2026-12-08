#include <stdio.h>
unsigned char f(int v){ return v; }
signed char g(int v){ return v + 1; }
float h(double d){ return d; }
int main(void){
  int a = f(300);
  int b = g(127);
  double c = h(0.1);
  long long d = f(-1) + g(-129);
  printf("%d %d %.17g %lld\n", a, b, c, d);
  return 0;
}
