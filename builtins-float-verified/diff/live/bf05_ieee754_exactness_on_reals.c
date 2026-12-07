/* bug_ieee754_exactness_on_reals (#109): Numerors decides that 1e10 + r is
   exact because the real value of r is 0, although its floating-point value
   is not.  Analyse with -eva-domains numerors -eva-numerors-interaction none. */
#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#endif

int main(void)
{
  double a = 0.1;
  float f = 0.1f;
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
