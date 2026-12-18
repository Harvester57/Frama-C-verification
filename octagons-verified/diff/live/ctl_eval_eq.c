#include "__fc_builtin.h"
int main(void) {
  int x = Frama_C_interval(0, 10);
  int y = x + 1;
  int eq = (x == y);
  /*@ check eq == 0; */
  return eq;
}
