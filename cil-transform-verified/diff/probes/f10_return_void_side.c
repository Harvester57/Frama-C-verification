#include <stdio.h>
int g;
void f(int x){
  if (x == 1) return;
  while (1) { g++; if (g > x) return; if (g == 4) break; }
  g += 100;
}
int main(void){ f(1); f(3); f(2); f(10); printf("%d\n", g); return 0; }
