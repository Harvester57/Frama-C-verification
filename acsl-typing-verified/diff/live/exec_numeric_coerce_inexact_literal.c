/* Execution witness for issue 236: after x = 0.1 the divisor (x != 0.1)
   is 0, so 10 / (x != 0.1) divides by zero. The division itself is not
   executed (UB); the program prints the divisor and exits 1 when it is 0. */
#include <stdio.h>
volatile double x;
int main(void)
{
  int cond;
  x = 0.1;
  cond = (x != 0.1);
  printf("cond=%d\n", cond);
  if (cond == 0) {
    printf("divisor is zero: 10 / (x != 0.1) would trap\n");
    return 1;
  }
  return 0;
}
