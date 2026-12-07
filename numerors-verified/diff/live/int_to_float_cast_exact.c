#include "__fc_builtin.h"
int main(void) {
  int i = 16777217;
  float f = (float)i;
  long long k = 9007199254740993LL;
  double d = (double)k;
  Frama_C_domain_show_each(f, d);
  Frama_C_show_each(f, d);
  return 0;
}
