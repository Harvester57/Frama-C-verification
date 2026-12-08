/* Run-time witness for hexfloat.c: 0x1.8p1f is 3.0f, not 0.0. */
#include <stdio.h>
static float g(void) { return 0x1.8p1f; }
int main(void) { float r = g(); printf("g()=%g\n", (double)r); return r == 0.0f ? 0 : 1; }
