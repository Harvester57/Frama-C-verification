#include <stdio.h>
int cnt;
int *g(int *p){ cnt++; return p; }
int main(void){
  int n = 4;
  int a[n];
  int (*pa)[n] = &a;
  size_t s1 = sizeof(*pa);
  size_t s2 = sizeof(a[cnt++]);
  size_t s3 = sizeof(g(a)[0]);
  printf("%d %d %d %d\n", (int)s1, (int)s2, (int)s3, cnt);
  return 0;
}
