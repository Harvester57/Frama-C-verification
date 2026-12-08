#include <stdio.h>
int main(void){
  int s = 0;
  for (int i = 0; i < 4; i++) {
    int *a = (int[]){i, 7, 9};
    a[1]++;
    s = s * 10 + a[1];
  }
  int *z = (int[3]){0};
  for (int j = 0; j < 3; j++) { z[j] += j + 1; }
  printf("%d %d %d %d\n", s, z[0], z[1], z[2]);
  return 0;
}
