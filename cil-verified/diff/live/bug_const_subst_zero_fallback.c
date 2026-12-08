/* bug_const_subst_zero_fallback: under -constfold,
   Substitute_const_globals replaces a read of a const global array at an
   offset that is not a constant offset of its initializer by 0
   (replace_by_zero), including variable and out-of-bounds indices.
   Ground truth (gcc, clang, `frama-c -eva`): a = 20, c = 4;
   `frama-c -constfold -eva`: a = 0, c = 0, and the out-of-bounds read
   tab[5] loses its alarm. */
#include "show.h"
const int tab[3] = { 10, 20, 30 };
const int m2[2][2] = { { 1, 2 }, { 3, 4 } };
volatile int nd;
int oob(void) { return tab[5]; }
int main(void)
{
  int j = 1;
  SHOW(a, tab[j]);
  SHOW(c, m2[1][j]);
  if (nd) return oob();
  return 0;
}
