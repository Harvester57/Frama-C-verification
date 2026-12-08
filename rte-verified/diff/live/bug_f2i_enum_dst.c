// DEFECT: bug_f2i_enum_dst
// ROLE: bug
// FRAMAC:
// UB: yes
// EXPECT: absent float_to_int
// OBSERVED: no float_to_int alarm on a conversion to an enumerated type
#include <stdio.h>
enum E { A, B };
enum E f4(double d) { return (enum E)d; }
int main(void) {
  volatile double big = -1e20;
  printf("%d\n", (int)f4(big));
  return 0;
}
