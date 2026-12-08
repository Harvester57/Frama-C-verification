/* Control of bug_constexpr_lnot_logic_rejected: the same constant
   expressions with the logical negation as the right operand are folded by
   every implementation: e = 0, g = 1, n = 1, c = 1. */
#include "show.h"
enum { E = 0 || !1 };
int g = 1 && !0;
int a[0 || !0];
int main(void)
{
  int c = 0;
  switch (g) {
  case 1 && !0: c = 1; break;
  default: break;
  }
  SHOW(e, E);
  SHOW(g, g);
  SHOW(n, sizeof a / sizeof a[0]);
  SHOW(c, c);
  return 0;
}
