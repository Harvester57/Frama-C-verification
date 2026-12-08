#include <stdio.h>
int *f(int v){ static int keep; int loc = v * 2; keep = loc; return &keep; }
int g(int v){ int loc = v; int *p = &loc; *p += 1; return loc; }
int main(void){
  int *p = f(4); int *q = f(5);
  printf("%d %d %d %d\n", *p, *q, p == q, g(1) + g(2));
  return 0;
}
