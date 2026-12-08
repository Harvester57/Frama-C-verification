// DEFECT: design_infer_assigns_ptr_to_ptr
// ROLE: bug
// CLASS: design
// ISSUE: none
// UB: no
// RUN: frama-c {src} -wp -wp-prover alt-ergo -wp-timeout 20 -wp-par 1 -then -report -then -print -no-unicode
// EXPECT: present Neither code nor specification for function f_pp
// EXPECT: present assigns \\nothing; \*/ void f_pp\(int \*\*pp\);
// EXPECT: present \[ Valid \] Assertion 'A'
// EXPECT: present \[ Valid \] Assertion 'G'
// CC_EXPECT: present a=2 p_is_&a=0
// CC_EXPECT: present g=2
// OBSERVED: the generated (warned) contract of a prototype taking int ** is assigns \nothing; WP proves A (and G for a global write) while the implementation writes **pp, *pp and g
#ifndef __FRAMAC__
#include <stdio.h>
#endif
void f_pp(int **pp);
void f_glob(void);
extern int g;

#ifndef __FRAMAC__
static int other = 7;
void f_pp(int **pp) { **pp = 2; *pp = &other; }
void f_glob(void) { g = 2; }
#endif

int g = 1;
int main(void) {
  int a = 1;
  int *p = &a;
  f_pp(&p);
  //@ assert A: a == 1 && p == &a;
  f_glob();
  //@ assert G: g == 1;
#ifndef __FRAMAC__
  printf("a=%d p_is_&a=%d g=%d\n", a, p == &a, g);
#endif
  return 0;
}
