#include "__fc_builtin.h"
int main(void) {
  float f = 0.1f;
  double d = f;
  double g = d - 0.09375;
  float h = (float)g;
  Frama_C_domain_show_each(g, h);
  Frama_C_show_each(g, h);
  return 0;
}
