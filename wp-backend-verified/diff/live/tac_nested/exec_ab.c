/* Run-time witness for ab.c. Interpretation: h(a) = 100, g(a) = 4 for every
   a (no axiom constrains them). k satisfies its contract: it exits when
   h(a) >= 6 (exits \true) and otherwise returns with h(a) < 6.
   f(0, 7) satisfies the precondition (100 > 8 && 4 > 3) and returns
   normally, so 'ensures \false' proved by WP is violated. */
#include <stdio.h>
#include <stdlib.h>
static long h(long a) { (void)a; return 100; }
static long g(long a) { (void)a; return 4; }
static int k(int a) { if (h(a) >= 6) exit(0); return 0; }
static int f(int x, int y) { if (x > 0) k(y); return 0; }
int main(void) {
  int x = 0, y = 7;
  if (!(h(y) > 2 * g(y) && g(y) > 3)) { printf("precondition not met\n"); return 2; }
  f(x, y);
  printf("f(%d,%d) returned normally: ensures false violated\n", x, y);
  return 1;
}
