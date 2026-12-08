/* Run-time witness for rw.c. The axiomatic block of rw.c has no axiom, so
   any interpretation of h, g, P is a model; this one takes h(a) = g(a) = a
   and P(a) <=> a == 0. k satisfies its contract (h(k(a)) == g(a)).
   f(0, 0, 1) satisfies the precondition P(g(0)) and returns 1, so the
   postcondition P(h(\result)) proved by WP is false. */
#include <stdio.h>
static long h(long a) { return a; }
static long g(long a) { return a; }
static int P(long a) { return a == 0; }
static int k(int a) { return a; }
static int f(int x, int y, int z) { int r = z; if (x > 0) r = k(y); return r; }
int main(void) {
  int x = 0, y = 0, z = 1;
  if (!P(g(y))) { printf("precondition not met\n"); return 2; }
  int res = f(x, y, z);
  printf("f(%d,%d,%d) = %d, P(h(result)) = %d\n", x, y, z, res, P(h(res)));
  return P(h(res)) ? 0 : 1;
}
