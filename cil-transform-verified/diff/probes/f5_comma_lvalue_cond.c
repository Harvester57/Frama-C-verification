#include <stdio.h>
int main(void){
  int x = 0, y = 0, z = 1;
  int r = (x++, y++, z) ? (x += 10, x) : (y += 10, y);
  int q = (z = 0, z) ? 1 : (z ? 2 : 3);
  printf("%d %d %d %d %d\n", x, y, z, r, q);
  return 0;
}
