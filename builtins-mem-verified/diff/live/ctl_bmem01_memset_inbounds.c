/* Control for BMEM-01 (#49): same memset(b, 0, n) with n in [1..2] (in-bounds). */
#include <string.h>
#include <__fc_builtin.h>

int reached = 0;

int main(void) {
  char b[2] = {1, 2};
  size_t n = Frama_C_size_t_interval(1, 2);
  memset(b, 0, n);
  reached = 1;
  return b[0] + reached;
}
