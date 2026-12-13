/* #176: f of the reproducer; p == &x at the two checks, so \valid(&x) and
   !\valid(p) cannot both hold. x is const: by the ACSL definition of \valid
   (\valid_read plus writable), \valid(&x) is the false one. */
#include <stdio.h>

void f(void) {
  const int x = 1;
  const int *p = &x;
  printf("p==&x: %d, x=%d\n", p == &x, *p);
}

int main(void) {
  f();
  printf("f returned normally\n");
  return 0;
}
