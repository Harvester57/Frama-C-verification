/* ctl_cond_assign_tresult (#243 control): the same conditionals as
   initializers, which Frama-C lowers through a temporary of the result
   type unsigned int. */
#include <stdio.h>
volatile int c = 1;
int main(void) {
  long long x = c ? -1 : 0u;
  double d = c ? -1 : 0u;
  /*@ assert x == 4294967295; */
  printf("%lld %.1f\n", x, d);
  return 0;
}
