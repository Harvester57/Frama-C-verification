/* bug_constfold_int_to_float_double_round: Cil.constFold folds a cast of
   an integer constant to float with Z.to_float (binary64) followed by
   round_to_single_precision: two roundings.  2^54 + 2^30 + 1 is
   0x1.000002p54 when rounded once (gcc, clang) and 0x1p54 when rounded
   through binary64.  Default path: the enum constant (accepted by gcc and
   clang) is 1 compiled and 0 in Frama-C; -constfold path: the global
   initializer is folded to 0x1p54. */
#include "show.h"
enum { Q1 = (long long)(float)18014399583223809LL == 18014400656965632LL };
float g = (float)18014399583223809LL;
int main(void)
{
  SHOW(q1, Q1);
  SHOWF(g, g);
  return 0;
}
