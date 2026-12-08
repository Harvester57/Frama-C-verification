#include <stdio.h>
int main(void){
  int n = 0, s = 0, l0 = -1, l1 = -1; int *last = 0;
  while ((last = (int[]){n, n + 1})[0] < 3) { s += last[1]; last[1] = 50; n++; l0 = last[0]; l1 = last[1]; }
  printf("%d %d %d\n", s, l0, l1);
  return 0;
}
