#include <stdio.h>
int main(void){
  int s = 0, last = 0;
  for (int i = 0; i < 3; i++) {
    int *p = (int[]){1, 2, 3};
    s += p[0]; p[0] += 10; last = p[0];
  }
  printf("%d %d\n", s, last);
  return 0;
}
