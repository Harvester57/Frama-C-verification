#include <stdio.h>
int main(void){
  int n = 1, acc = 0;
top: {
    int v[n];
    for (int i = 0; i < n; i++) v[i] = n;
    acc = acc * 10 + (int)(sizeof v / sizeof v[0]) + v[n-1];
  }
  if (++n < 4) goto top;
  printf("%d\n", acc);
  return 0;
}
