#include <stdio.h>
int main(void){
  int s = 0;
  for (int i = 1; i < 5; i++) {
    int *p = (int[]){i, 0};
    p[1] += 5;
    int v[i];
    v[i-1] = p[1] + i;
    s = s * 10 + v[i-1] % 10 + (int)(sizeof v / sizeof(int));
  }
  printf("%d\n", s);
  return 0;
}
