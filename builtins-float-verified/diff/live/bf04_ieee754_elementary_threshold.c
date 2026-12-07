/* bug_ieee754_elementary_threshold (#108): Numerors drops the rounding error
   of x * 3.0 because |x * 3.0| < 2^-53.  Analyse with
   -eva-domains numerors -eva-numerors-interaction none. */
#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#endif

int main(void)
{
  double x = 1e-20;
  double y = x * 3.0;
#ifdef __FRAMAC__
  Frama_C_domain_show_each(y);
#else
  printf("x %a\ny %a\n", x, y);
#endif
  return 0;
}
