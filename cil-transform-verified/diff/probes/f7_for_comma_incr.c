#include <stdio.h>
int main(void){
  int s = 0, i, j;
  for (i = 0, j = 20; i < j; i += 2, j--) {
    if (i == 4) continue;
    s += i * j;
  }
  printf("%d %d %d\n", s, i, j);
  return 0;
}
