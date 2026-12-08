/* Control of bug_constfold_logical_unnormalized: the same expressions with
   operands already normalized to 0 / 1 by a comparison are folded
   correctly in every mode: a = 1, b = 1, c = 1. */
#include "show.h"
int y = 9;
int main(void)
{
  int a = (((y * 0 + 5) != 0) && (7 != 0)) & 3;
  int b = ((y * 0 != 0) || (80 != 0)) * 1;
  int c = (((y & 0) + 2 != 0) && (4 != 0)) == 1;
  SHOW(a, a);
  SHOW(b, b);
  SHOW(c, c);
  return 0;
}
