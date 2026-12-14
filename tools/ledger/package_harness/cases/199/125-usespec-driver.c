/* GH #125 (package 199, the postcondition variant of the issue): behavior
   'never' (assumes a != b) ensures a == 7, behaviors complete with 'eq'
   (assumes a == b). At the call a == b, so 'never' is inactive and its
   postcondition holds vacuously. Eva analyses f from its contract
   (-eva-use-spec f); the program runs the same body. */
#include <stdio.h>

volatile int nondet;

/*@ assigns \result \from a, b;
    behavior never:
      assumes a != b;
      ensures a == 7;
    behavior eq:
      assumes a == b;
      ensures \result == 0;
    complete behaviors;
*/
int f(int a, int b) { return a != b ? 1 : 0; }

int main(void) {
#ifndef __FRAMAC__
  nondet = 1;
#endif
  int a = nondet % 2;
  int b = a;
  printf("at call f: a=%d b=%d assumes_never(a!=b)=%d\n", a, b, a != b);
  int r = f(a, b);
  /*@ check reached_after_call: \true; */
  printf("after call f: r=%d\n", r);
  return 0;
}
