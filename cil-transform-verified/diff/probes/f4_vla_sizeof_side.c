#include <stdio.h>
int main(void){
  int n = 3, k = 0;
  int a[n][n + 1];
  size_t s1 = sizeof(a[k++]);   /* VLA operand: k++ evaluated */
  int b[5];
  size_t s2 = sizeof(b[k++]);   /* non-VLA: not evaluated */
  size_t s3 = sizeof(int[++n]); /* VLA type: ++n evaluated */
  printf("%d %d %d %d %d\n", (int)s1, (int)s2, (int)s3, k, n);
  return 0;
}
