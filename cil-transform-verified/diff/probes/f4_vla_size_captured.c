#include <stdio.h>
int main(void){
  int n = 4;
  int a[n];
  n = 10;
  printf("%d\n", (int)(sizeof(a) / sizeof(a[0])));
  for (int i = 0; i < 4; i++) a[i] = i;
  printf("%d\n", a[3]);
  return 0;
}
