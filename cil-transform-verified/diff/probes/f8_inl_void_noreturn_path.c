#include <stdio.h>
int g;
void f(int c){ if (c) { g += 1; return; } g += 100; }
int main(void){
  f(1); f(0);
  for (int i = 0; i < 3; i++) f(i & 1);
  printf("%d\n", g);
  return 0;
}
