/* Execution witness for issue 238: C99 (and ACSL) / and % truncate toward
   zero, so -7/2 = -3 and -7%2 = -1 (Euclidean would give -4 and 1).
   Exits 1 deliberately to mark the witness. */
#include <stdio.h>
volatile int a = -7, b = 2;
int main(void)
{
  printf("-7/2=%d -7%%2=%d\n", a / b, a % b);
  return 1;
}
