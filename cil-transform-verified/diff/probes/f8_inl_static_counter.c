#include <stdio.h>
int f(int x){ static int cnt = 0; cnt += x; return cnt; }
int main(void){
  int a = f(1);
  int b = f(10);
  int c = f(100) + f(1000);
  printf("%d %d %d\n", a, b, c);
  return 0;
}
