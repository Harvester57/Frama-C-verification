/* GH #125 (package 199, case perbhv): the precondition of behavior
   'never' (assumes a != b) gets status Invalid although a == b at the call.
   Frama-C analyses f from its contract (no body under __FRAMAC__), as in
   the package. The native build links a body of f that satisfies the
   contract: behavior 'never' is active only when a != b, where it returns 1. */
#include <stdio.h>

volatile int nondet;

/*@ assigns \result \from a, b;
    behavior never:
      assumes a != b;
      requires a == 5;
      ensures \result == 1; */
int f(int a, int b);

#ifndef __FRAMAC__
int f(int a, int b) { return a != b ? 1 : 0; }
#endif

int main(void) {
#ifndef __FRAMAC__
  nondet = 1;
#endif
  int a = nondet % 2;
  int b = a;
  printf("at call f: a=%d b=%d assumes(a!=b)=%d (a==5)=%d "
         "requires_for_never(a!=b ==> a==5)=%d\n",
         a, b, a != b, a == 5, (a == b) | (a == 5));
  int r = f(a, b);
  /*@ check reached_after_call: \true; */
  printf("after call f: r=%d\n", r);
  return 0;
}
