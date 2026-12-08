#include <stdio.h>
int cnt;
int f(void){ return ++cnt; }
struct S { int x; } sf(void){ cnt += 10; struct S s = {cnt}; return s; }
int main(void){
  f(); (void)f(); (f()); f() + f(); sf(); (void)sf().x;
  int unused = f();
  printf("%d\n", cnt);
  return 0;
}
