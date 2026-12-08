// DEFECT: bug_f2i_typedef_dst
// ROLE: bug
// FRAMAC:
// UB: yes
// EXPECT: absent float_to_int
// OBSERVED: no float_to_int alarm on a conversion to a typedef'd integer type
#include <stdint.h>
#include <stdio.h>
typedef int myint;
myint f1(double d) { return (myint)d; }
int32_t f2(double d) { int32_t x = d; return x; }
uint8_t f3(float d) { return (uint8_t)d; }
int main(void) {
  volatile double big = 1e10;
  volatile float k = 1000.0f;
  printf("%d %d %d\n", (int)f1(big), (int)f2(big), (int)f3(k));
  return 0;
}
