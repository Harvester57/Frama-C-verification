#include <stdio.h>
int cnt;
int f(int v){ cnt++; return v > 2; }
int main(void){
  int i = 0, s = 0;
  while (!f(i)) { i++; s += f(i) ? 10 : 1; }
  if (f(1) && f(5)) s += 100;
  s += f(0) || f(9);
  printf("%d %d %d\n", s, i, cnt);
  return 0;
}
