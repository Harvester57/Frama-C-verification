// DEFECT: bug_shift_trivial_false_invalid
// ROLE: bug
// FRAMAC: -warn-unsigned-overflow
// UB: no
// EXPECT: present guaranteed RTE: assert signed_overflow: 2147483647 << 0 <= 2147483647
// OBSERVED: a valid assertion is emitted with status invalid (False_if_reachable)
#include <stdio.h>
int f(void) { int r = 2147483647 << 0; return r; }
unsigned g(void) { unsigned r = 4294967295U << 0; return r; }
int main(void) { printf("%d %u\n", f(), g()); return 0; }
