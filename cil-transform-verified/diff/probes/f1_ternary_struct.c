#include <stdio.h>
struct S { int a; char b; double c; };
int cnt;
struct S mk(int a){ cnt++; struct S s = {a, (char)(a+1), a*0.5}; return s; }
int main(void){
  int k = 3;
  struct S s = (k > 2) ? mk(1) : mk(2);
  struct S t = (k > 5) ? mk(3) : mk(4);
  int v = ((k&1) ? mk(7) : mk(8)).a;
  printf("%d %d %g %d %d %g %d %d\n", s.a, s.b, s.c, t.a, t.b, t.c, v, cnt);
  return 0;
}
