// DEFECT: bug_f2i_typedef_dst
// ROLE: ctrl
// FRAMAC:
// UB: yes
// EXPECT: present float_to_int: d < 2147483648
// OBSERVED: the same conversion to plain int is guarded
#include <stdio.h>
int f1(double d) { return (int)d; }
int main(void) {
  volatile double big = 1e10;
  printf("%d\n", f1(big));
  return 0;
}
