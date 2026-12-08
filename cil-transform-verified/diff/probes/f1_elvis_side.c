#include <stdio.h>
int main(void){
  int i = 0, a[4] = {0, 5, 0, 7};
  int r = a[i++] ?: a[i++] ?: 99;
  int q = a[++i] ?: -1;
  printf("%d %d %d\n", r, q, i);
  return 0;
}
