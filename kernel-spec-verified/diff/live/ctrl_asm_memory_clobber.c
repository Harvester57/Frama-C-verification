// DEFECT: design_asm_memory_clobber
// ROLE: ctrl
// CLASS: design
// ISSUE: none
// UB: no
// RUN: frama-c {src} -wp -wp-prover alt-ergo -wp-timeout 20 -wp-par 1 -then -report -then -print -no-unicode
// EXPECT: present assigns \*\(p \+ \(\.\.\)\);
// EXPECT: present \[ - \] Assertion 'X0'
// CC_EXPECT: present x=5
// OBSERVED: the same store through a pointer variable operand gets assigns *(p + (..)) and the assertion stays unproved
#ifndef __FRAMAC__
#include <stdio.h>
#endif
int main(void) {
  int x = 0;
  int *p = &x;
  __asm__ volatile ("movl $5, (%0)" : : "r"(p) : "memory");
  //@ assert X0: x == 0;
#ifndef __FRAMAC__
  printf("x=%d\n", x);
#endif
  return 0;
}
