/* GH #126 (package 199, case forannot): 'for never: assert a == 7' gets
   status Invalid although behavior 'never' (assumes a != b) is never active.
   Frama-C analyses the nondeterministic input; the native build uses
   nondet = 1, inside the range Eva computes for a (nondet % 2). */
#include <stdio.h>

volatile int nondet;

/*@ behavior never:
      assumes a != b;
*/
int f(int a, int b) {
  int r = a - b;
  printf("in f before assertion: a=%d b=%d assumes(a!=b)=%d (a==7)=%d "
         "for_never_assert(a!=b ==> a==7)=%d\n",
         a, b, a != b, a == 7, (a == b) | (a == 7));
  /*@ for never: assert a == 7; */
  return r;
}

int main(void) {
#ifndef __FRAMAC__
  nondet = 1;
#endif
  int a = nondet % 2;
  int b = a;
  int r = f(a, b);
  printf("main after f: r=%d\n", r);
  return 0;
}
