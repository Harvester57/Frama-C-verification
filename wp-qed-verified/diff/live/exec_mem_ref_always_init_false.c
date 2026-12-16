#include <stdio.h>
static void f(int *p) { *p = 1; }
int main(void) {
  int x;
  f(&x);
  printf("x=%d\n", x);
  return 0;
}
