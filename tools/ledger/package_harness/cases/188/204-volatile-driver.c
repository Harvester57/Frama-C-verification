/* GH #204 driver (package 188, case volatile): the package's file plus a
   printf of the value read. */
#include <stdio.h>

const volatile int hw = 5;

int read_hw(void) { return hw; }

int main(void) {
  int h = read_hw();
  printf("h = %d\n", h);
  return 0;
}
