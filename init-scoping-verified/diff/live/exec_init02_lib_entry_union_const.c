/* Concrete C99 witness for INIT-02 (#63): mutable union member u.b can be modified before entry. */
#include <stdio.h>

union U { const int a; int b; };
union U u = { 42 };

static int lib_entry(void) {
  return u.b;
}

int main(void) {
  u.b = 99;
  int r = lib_entry();
  printf("r=%d\n", r);
  return 0;
}
