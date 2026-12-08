// DEFECT: bug_f2i_enum_dst
// ROLE: ctrl
// FRAMAC:
// UB: yes
// EXPECT: present float_to_int: d < 4294967296
// OBSERVED: the same conversion to the enum's compatible type unsigned int is guarded
#include <stdio.h>
unsigned f4(double d) { return (unsigned)d; }
int main(void) {
  volatile double big = -1e20;
  printf("%u\n", f4(big));
  return 0;
}
