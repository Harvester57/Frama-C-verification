/* Control of bug_constfold_absorb_ub: absorbing operands without undefined
   behavior; folding to 0 is correct with and without -constfold. */
#include "show.h"
int main(void)
{
  volatile int v = 5;
  int y = v;
  SHOW(mul, 0 * (y / 2));
  SHOW(shl, 0 << (y - 1));
  SHOW(and, 0 & (y % 3));
  return 0;
}
