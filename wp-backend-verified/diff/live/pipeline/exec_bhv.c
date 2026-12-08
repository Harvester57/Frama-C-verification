/* Run-time witness for bhv.c: with x = 0 behavior B is active and the
   assertion 'for A, B: assert pos: x > 0' fails. */
#include <stdio.h>
static int f(int x) { if (!(x > 0)) { printf("x=%d: behavior B active, 'for A,B: assert x > 0' VIOLATED\n", x); return -1; } return x; }
int main(void) { return f(0) == -1 ? 1 : 0; }
