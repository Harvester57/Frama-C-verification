/* #173: int x, y; ensures &x < &y && &y < &x. Relational comparison of
   pointers to different objects is undefined in C, so the addresses are
   compared as uintptr_t. */
#include <stdint.h>
#include <stdio.h>

int x, y;

void f(void) {
  x = 1;
  y = 2;
}

int main(void) {
  f();
  uintptr_t ux = (uintptr_t)(void *)&x, uy = (uintptr_t)(void *)&y;
  printf("&x=%#jx &y=%#jx x<y:%d y<x:%d both:%d\n", (uintmax_t)ux, (uintmax_t)uy,
         ux < uy, uy < ux, ux < uy && uy < ux);
  return 0;
}
