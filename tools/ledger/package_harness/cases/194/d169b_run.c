/* #169 variant (variants/v169b.c): f with no out-of-bounds access, called on
   struct S arr[2] (precondition \valid(p + (0..1))). If WP proves
   ensures \false for it, a normal return violates the post-condition. */
#include <stdio.h>

struct S { int a[2]; };

void f(struct S *p) {
  struct S s1 = *p;
  p[1].a[0] = p[1].a[0] + 1;
  struct S s2 = *p;
  printf("in f: s1={%d,%d} s2={%d,%d} p[1].a[0]=%d\n", s1.a[0], s1.a[1], s2.a[0], s2.a[1], p[1].a[0]);
}

int main(void) {
  struct S arr[2] = { { { 1, 2 } }, { { 3, 4 } } };
  f(arr);
  printf("f returned normally (ensures \\false violated)\n");
  return 0;
}
