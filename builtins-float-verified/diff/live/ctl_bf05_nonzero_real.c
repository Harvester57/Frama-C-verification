#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#endif

int main(void)
{
  double a = 0.1;
  float f = 0.2f;
  double b = (double)f;
  double r = a - b;
  double s = 1e10 + r;
#ifdef __FRAMAC__
  Frama_C_domain_show_each(s);
#else
  printf("r %a\ns %a\n", r, s);
#endif
  return 0;
}
