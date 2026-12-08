/* bug_constfold_absorb_ub: under -constfold, the absorbing rules of
   Cil.constFoldBinOp (0 * e, 0 << e, 0 & e) drop an operand that has
   undefined behavior.  Ground truth: each function divides by zero or
   shifts by a negative count; `frama-c -eva` reports one alarm per
   function, `frama-c -constfold -eva` reports none of them. */
volatile int nd;
int f_mul(int y) { return 0 * (y / 0); }
int f_shl(int y) { return 0 << (y - 1); }
int f_and(int y) { return 0 & (y % 0); }
int main(void)
{
  int r = 0;
  if (nd) r = f_mul(nd);
  if (nd) r = f_shl(0);
  if (nd) r = f_and(nd);
  return r;
}
