#include <stdio.h>
int main(void){
  int i = 0, s = 0;
  while (i++ < 5) { if (i == 2) continue; s += i; }
  int j = 0;
  while (1) { if (j++ >= 4) break; s *= 2; }
  printf("%d %d %d\n", s, i, j);
  return 0;
}
