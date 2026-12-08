#include <stdio.h>
int x = 1000;
int f(int y){ int x = y + 1; { int y = x * 2; x = y; } return x + y; }
int main(void){
  int x = 5, y = 7;
  int r = f(x) + f(y) + x + y;
  printf("%d %d %d %d\n", r, x, y, f(0));
  return 0;
}
