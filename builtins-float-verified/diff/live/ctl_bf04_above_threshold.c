#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#endif

int main(void)
{
  double x = 1e-10;
  double y = x * 3.0;
#ifdef __FRAMAC__
  Frama_C_domain_show_each(y);
#else
  printf("x %a\ny %a\n", x, y);
#endif
  return 0;
}
