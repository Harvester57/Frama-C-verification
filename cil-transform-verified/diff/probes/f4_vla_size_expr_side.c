#include <stdio.h>
int cnt;
int f(int x){ cnt++; return x; }
int main(void){
  int a[f(3)];
  int b[f(2)][f(4)];
  size_t s = sizeof(a) + sizeof(b) + sizeof b[0];
  printf("%d %d\n", (int)s, cnt);
  return 0;
}
