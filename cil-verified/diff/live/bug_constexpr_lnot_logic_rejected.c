/* bug_constexpr_lnot_logic_rejected: a logical negation as the left operand
   of && or || in an integer constant expression (C99 6.6p6) is rejected.
   Cabs2cil.doCondExp builds UnOp(LNot, Const) for !e without folding it,
   so simplify_binop keeps CEOr/CEAnd, which is compiled with a temporary;
   the constant contexts then abort ("Constant expression tmp has effects",
   "Constant initializer ... not an integer", "Case statement with a
   non-constant", "bitfield width is not a valid integer constant").
   gcc and clang (-std=c99 -pedantic-errors): e = 0, g = 1, n = 1, c = 1. */
#include "show.h"
enum { E = !1 || 0 };
int g = !0 && 1;
int a[!0 || 0];
int main(void)
{
  int c = 0;
  switch (g) {
  case !0 && 1: c = 1; break;
  default: break;
  }
  SHOW(e, E);
  SHOW(g, g);
  SHOW(n, sizeof a / sizeof a[0]);
  SHOW(c, c);
  return 0;
}
