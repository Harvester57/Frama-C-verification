#include <stdio.h>
int main(void){
  int i = 0, s = 0;
  do {
    i++;
    if (i % 3 == 0) continue;
    s += i;
  } while (i < 10);
  int j = 5;
  do { if (--j == 2) continue; s += j * 100; } while (j > 0);
  printf("%d %d\n", s, i);
  return 0;
}
