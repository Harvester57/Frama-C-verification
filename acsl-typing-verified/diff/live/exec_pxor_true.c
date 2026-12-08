/* Execution witness for issue 237: \true ^^ (x == x) evaluates to 0, so
   assertion A is false at runtime. Exits 1 when the xor is 0. */
#include <stdio.h>
volatile int x = 3;
int main(void)
{
  int q = (x == x);
  int v = (!!1) != (!!q);
  printf("xor=%d\n", v);
  if (v == 0) {
    printf("assert A: \\true ^^ (x == x) is false at runtime\n");
    return 1;
  }
  return 0;
}
