#include "__fc_builtin.h"
#include <math.h>
int main(void) {
  double x = 1.0;
  int n = Frama_C_interval(0, 1000);
  for (int i = 0; i < n; i++) x = x + 1.0;
  Frama_C_domain_show_each(x);
  double s = sqrt(x);
  Frama_C_domain_show_each(s);
  return 0;
}
