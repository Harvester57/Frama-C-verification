#include <stdio.h>
typedef int T;
static int apply(int (T), int (T));
static int apply(int (*a)(int), int (*b)(int)) {
  return a(1) + b(2);
}
static int inc(int x) { return x + 1; }
int main(void) {
  int r = apply(inc, inc);
  printf("apply=%d\n", r);
  return r == 5 ? 1 : 0;
}
