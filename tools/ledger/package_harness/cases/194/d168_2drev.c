/* #168: run f of the reproducer on a struct satisfying its precondition
   (p->a[0][1] == 1 && p->a[1][0] == 2). WP proves ensures \result == 2. */
#include <stdio.h>

struct S { int a[2][3]; };

int f(struct S *p) {
  struct S s = *p;
  return s.a[0][1];
}

int main(void) {
  struct S s = { { { 0, 1, 0 }, { 2, 0, 0 } } };
  printf("pre: a[0][1]=%d a[1][0]=%d\n", s.a[0][1], s.a[1][0]);
  int r = f(&s);
  printf("f returned %d; ensures \\result == 2 holds: %d\n", r, r == 2);
  return 0;
}
