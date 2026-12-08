#include <stdio.h>
int cnt;
int g(void){ return ++cnt; }
int f(int a, int b){ a += b; b = a * 2; return a + b; }
int main(void){
  int x = f(g(), 1);
  int y = f(g(), 5);
  int z = f(x, x);
  printf("%d %d %d %d\n", x, y, z, cnt);
  return 0;
}
