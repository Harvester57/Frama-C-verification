/* Concrete C99 witness for BMEM-01 (#49): n = 2 is valid in-bounds memset(b, 0, 2). */
#include <stdio.h>
#include <string.h>

int reached = 0;

int main(void) {
  char b[2] = {1, 2};
  size_t n = 2;
  memset(b, 0, n);
  reached = 1;
  int ret = b[0] + reached;
  printf("reached=%d ret=%d\n", reached, ret);
  return 0;
}
