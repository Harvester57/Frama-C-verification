#include <stdio.h>
int main(void){
  int s = 0, i = 3;
  goto inside;
  for (i = 0; i < 6; i++) {
    s += 100;
  inside:
    s += i;
  }
  printf("%d %d\n", s, i);
  return 0;
}
