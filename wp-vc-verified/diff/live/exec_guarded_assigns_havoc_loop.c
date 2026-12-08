/* Concrete C99 witness for t2_for_loop_assigns_only_B.c: assert A (y == 0) fails for c == 0 */
#include <assert.h>
#include <stdio.h>
int y;
void f(int c) {
  setvbuf(stdout, 0, _IONBF, 0);
  y = 0;
  int i;
  for (i = 0; i < 10; i++) { if (c != 1) y = 1; }
  printf("c=%d y=%d\n", c, y);
  assert(y == 0); /* mirrors //@ assert A: y == 0; */
}
int main(void) { f(0); return y; }
