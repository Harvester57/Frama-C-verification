#include <stdio.h>
struct S { int a, b; };
struct S f(int x){
  struct S s = {x, x};
  if (x & 1) { struct S t = {s.b + 1, s.a - 1}; return t; }
  if (x > 4) return (struct S){99, 98};
  s.a *= 3;
  return s;
}
int main(void){
  int acc = 0;
  for (int i = 0; i < 7; i++) { struct S r = f(i); acc = acc * 7 + r.a - r.b; }
  printf("%d\n", acc);
  return 0;
}
