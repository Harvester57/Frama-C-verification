/* Control for issue 236: exact literal 0.5, the overflow alarm is
   genuinely false and must not be proved. */
#include <limits.h>
double x;
int h(void)
{
  x = 0.5;
  return INT_MAX + (x == 0.5);
}
