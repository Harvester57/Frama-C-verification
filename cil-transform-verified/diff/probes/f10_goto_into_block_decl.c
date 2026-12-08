#include <stdio.h>
int main(void){
  int r = 0, n = 0;
  goto in;
  {
    int k = 50;
    r += k;
  in:
    k = 7;
    r += k;
    if (++n < 3) goto in;
  }
  printf("%d %d\n", r, n);
  return 0;
}
