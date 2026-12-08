/* Control of bug_constfold_int_to_float_double_round: integers exactly
   representable in binary64 (|n| <= 2^53) are folded correctly. */
#include "show.h"
enum { Q1 = (long long)(float)16777217LL == 16777216LL };
float g = (float)9007199254740993LL;
int main(void)
{
  SHOW(q1, Q1);
  SHOWF(g, g);
  return 0;
}
