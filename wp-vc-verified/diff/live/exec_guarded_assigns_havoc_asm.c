#include <assert.h>
#include <stdio.h>
int y;
void f(int c) {
  setvbuf(stdout, 0, _IONBF, 0);
  y = 0;
  __asm__ volatile ("movl $1, %0" : "=m"(y));
  printf("c=%d y=%d\n", c, y);
  assert(y == 0); /* mirrors //@ assert A: y == 0; */
}
int main(void) { f(0); return y; }
