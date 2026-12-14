/* GH #200 driver (package 187, case absorb_enum): the package's enum. */
#include <stdio.h>

enum { E = 0 * (1 / 0) };

int main(void) {
  printf("E = %d\n", (int)E);
  return E;
}
