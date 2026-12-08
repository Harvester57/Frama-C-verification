#include <stdio.h>
int g;
int f(int x){
  if (x) { int t = g++; return t + (g += 10, g); }
  return (g *= 2);
}
int main(void){ int a = f(1); int b = f(0); printf("%d %d %d\n", a, b, g); return 0; }
