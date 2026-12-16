#include <stdio.h>
struct S { int a[2][3]; };
int f(struct S *p) {
  struct S s = *p;
  return s.a[0][1];
}
int main(void) {
  struct S s = { { { 0, 1, 0 }, { 2, 0, 0 } } };
  printf("r=%d\n", f(&s));
  return 0;
}
