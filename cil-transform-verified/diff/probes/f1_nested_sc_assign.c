#include <stdio.h>
int main(void){
  int i = 0, j = 0, r = 0;
  r = (i++ || j++) && (i++ && ++j) || (r = 42);
  printf("%d %d %d\n", i, j, r);
  int a = 0;
  int b = (a = 3) && (a += 2) && !(a -= 5) ? a + 100 : a - 100;
  printf("%d %d\n", a, b);
  return 0;
}
