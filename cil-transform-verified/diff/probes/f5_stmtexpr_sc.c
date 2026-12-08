#include <stdio.h>
int cnt;
int f(int v){ cnt++; return v; }
int main(void){
  int a = f(0) && ({ f(1); 1; });
  int b = f(1) || ({ f(1); 0; });
  int c = f(0) ? ({ f(9); 9; }) : ({ int z = f(4); z + 1; });
  printf("%d %d %d %d\n", a, b, c, cnt);
  return 0;
}
