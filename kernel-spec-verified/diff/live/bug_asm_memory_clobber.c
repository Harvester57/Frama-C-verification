// DEFECT: design_asm_memory_clobber
// ROLE: bug
// CLASS: design
// ISSUE: none
// UB: no
// RUN: frama-c {src} -wp -wp-prover alt-ergo -wp-timeout 20 -wp-par 1 -then -report -then -print -no-unicode
// EXPECT: present assigns \\nothing; \*/ __asm__ volatile \("movl \$5, \(%0\)"
// EXPECT: present Assuming no side effects beyond those mentioned in operands
// EXPECT: present \[ Partial \] Assertion 'X0' \([^)]*\) By Wp.typed \(v1\), with pending: - Assigns nothing at assembly
// CC_EXPECT: present x=5
// OBSERVED: asm with an address input and a "memory" clobber gets assigns \nothing (warned: the clobber is ignored); WP proves x == 0 with that generated contract as only pending hypothesis while the asm stores 5 into x
#ifndef __FRAMAC__
#include <stdio.h>
#endif
int main(void) {
  int x = 0;
  __asm__ volatile ("movl $5, (%0)" : : "r"(&x) : "memory");
  //@ assert X0: x == 0;
#ifndef __FRAMAC__
  printf("x=%d\n", x);
#endif
  return 0;
}
