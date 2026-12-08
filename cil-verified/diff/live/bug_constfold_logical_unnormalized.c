/* bug_constfold_logical_unnormalized: with -keep-logical-operators (CIL
   keeps && and || as BinOp(LAnd / LOr)), -constfold folds c && e and
   c || e with a constant operand to the other operand itself instead of
   (e != 0) (cil.ml:3940-3949: "LAnd/LOr appear in global initializers"):
   y * 0 + 5 folds to 5, then 5 && 7 folds to 7, not 1.
   gcc and clang: a = 1, b = 1, c = 1;
   frama-c -keep-logical-operators -constfold -eva: a = 3, b = 80, c = 0;
   frama-c -keep-logical-operators -eva: a = 1, b = 1, c = 1. */
#include "show.h"
int y = 9;
int main(void)
{
  int a = ((y * 0 + 5) && 7) & 3;
  int b = (y * 0 || 80) * 1;
  int c = ((y & 0) + 2 && 4) == 1;
  SHOW(a, a);
  SHOW(b, b);
  SHOW(c, c);
  return 0;
}
