/* bug_constfold_overflow_wrap: under -constfold, Cil.constFoldBinOp /
   Cil.constFold fold constant operations with undefined behavior through
   kinteger64 (truncation), so Eva reports no alarm.
   Ground truth: every function below has undefined behavior (C99 6.5p5,
   6.5.5p6, 6.5.7p4); `frama-c -eva` reports one alarm per function,
   `frama-c -constfold -eva` reports none of them. */
#include <limits.h>
volatile int nd;
int f_add(void) { return INT_MAX + 1; }
int f_div(void) { return INT_MIN / -1; }
int f_mod(void) { return INT_MIN % -1; }
int f_shl(void) { return 1 << 31; }
int f_neg(void) { return -INT_MIN; }
int f_shl_neg(void) { return -1 << 1; }
int main(void)
{
  int r = 0;
  if (nd) r = f_add();
  if (nd) r = f_div();
  if (nd) r = f_mod();
  if (nd) r = f_shl();
  if (nd) r = f_neg();
  if (nd) r = f_shl_neg();
  return r;
}
