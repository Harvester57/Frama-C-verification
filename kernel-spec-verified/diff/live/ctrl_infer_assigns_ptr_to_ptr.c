// DEFECT: design_infer_assigns_ptr_to_ptr
// ROLE: ctrl
// CLASS: design
// ISSUE: none
// UB: no
// RUN: frama-c {src} -wp -wp-prover alt-ergo -wp-timeout 20 -wp-par 1 -then -report -then -print -no-unicode
// EXPECT: present assigns \*p;
// EXPECT: absent \[ Valid \] Assertion 'A'
// CC_EXPECT: present a=2
// OBSERVED: a single-level pointer gets assigns *p and the false assertion stays unproved
#ifndef __FRAMAC__
#include <stdio.h>
#endif
void f_p(int *p);

#ifndef __FRAMAC__
void f_p(int *p) { *p = 2; }
#endif

int main(void) {
  int a = 1;
  f_p(&a);
  //@ assert A: a == 1;
#ifndef __FRAMAC__
  printf("a=%d\n", a);
#endif
  return 0;
}
