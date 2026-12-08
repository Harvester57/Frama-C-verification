#include <stdio.h>
int main(void){
  int n = 3, k = 0;
  int a[n];
  size_t s0 = sizeof(a);
  size_t s3 = sizeof(int[++n]);
  size_t s4 = sizeof(char[k++ + 2]);
  int b[5];
  size_t s2 = sizeof(b[k++]);
  printf("%d %d %d %d %d %d\n", (int)s0, (int)s3, (int)s4, (int)s2, k, n);
  return 0;
}
