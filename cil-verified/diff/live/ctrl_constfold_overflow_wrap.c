/* Control of bug_constfold_overflow_wrap: the same operations without
   undefined behavior fold to the C99 value; with and without -constfold
   Eva shows the values printed by the compiled program and no alarm. */
#include <limits.h>
#include "show.h"
int main(void)
{
  SHOW(add, INT_MAX - 1 + 1);
  SHOW(div, INT_MIN / 1);
  SHOW(mod, INT_MIN % 3);
  SHOW(shl, 1 << 30);
  SHOW(neg, -INT_MAX);
  SHOW(ushl, 1u << 31);
  return 0;
}
