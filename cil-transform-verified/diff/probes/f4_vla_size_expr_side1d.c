#include <stdio.h>
int cnt;
int f(int x){ cnt++; return x; }
int main(void){
  int a[f(3)];
  int n = 2;
  int b[n++ + f(1)];
  size_t s = sizeof(a) + sizeof(b);
  printf("%d %d %d\n", (int)s, cnt, n);
  return 0;
}
