/* #174: a call site that establishes requires \valid(p) && !\initialized(p):
   p = &x for an uninitialized local int x. f writes *p and returns, so
   ensures \false is violated. */
#include <stdio.h>

void f(int *p) {
  *p = 1;
}

int main(void) {
  int x;
  f(&x);
  printf("f returned normally, x=%d (ensures \\false violated)\n", x);
  return 0;
}
