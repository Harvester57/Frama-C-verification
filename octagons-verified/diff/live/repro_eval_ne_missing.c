#include "__fc_builtin.h"
int main(void) {
  int x = Frama_C_interval(0, 10);
  int y = x + 1;
  int ne = (x != y);
  /*@ check ne == 1; */
  return ne;
}
