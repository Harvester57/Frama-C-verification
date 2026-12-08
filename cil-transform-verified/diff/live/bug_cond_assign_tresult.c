/* bug_cond_assign_tresult (#243): a conditional of type unsigned int
   (int -1 and unsigned 0u) assigned to a long long lvalue: C99 6.5.15p5
   converts the chosen branch to unsigned int first (4294967295). */
#include <stdio.h>
volatile int c = 1;
int main(void) {
  long long x;
  double d;
  x = c ? -1 : 0u;
  d = c ? -1 : 0u;
  /*@ assert x == 4294967295; */
  printf("%lld %.1f\n", x, d);
  return 0;
}
