#include <stdio.h>
int main(void){
  int *p = 0; int s = 0;
  for (int i = 0; i < 3; i++) {
    p = (int[]){1, 2, 3};
    s += p[0]; p[0] += 10;
  }
  printf("%d %d\n", s, p[0]);
  return 0;
}
