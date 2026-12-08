/* Issue 236: same root cause on a signed_overflow alarm: (x == 0.1) is 1
   at runtime, so INT_MAX + 1 overflows, yet WP proves the RTE goal. */
#include <limits.h>
double x;
int h(void)
{
  x = 0.1;
  return INT_MAX + (x == 0.1);
}
