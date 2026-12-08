// DEFECT: bug_shift_trivial_false_invalid
// ROLE: ctrl
// FRAMAC: -warn-unsigned-overflow
// UB: no
// EXPECT: absent guaranteed RTE
// OBSERVED: a constant shift strictly below the maximum gets no alarm
#include <stdio.h>
int f(void) { int r = 1073741824 << 0; return r; }
int main(void) { printf("%d\n", f()); return 0; }
