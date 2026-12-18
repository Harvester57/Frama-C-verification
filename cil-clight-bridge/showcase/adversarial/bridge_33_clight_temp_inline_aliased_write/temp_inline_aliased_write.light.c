/* Adversarial Bridge-33: Tampered Clight performing `$61 = x; x = x + delta;
   y = $61;` (intervening write to `x` between temp definition and use) against
   CIL `x = x + delta; y = x;`. Tier C single-use KSSet forward-inlining must
   refuse to inline across an intervening write and reject with
   ControlFlowMismatch. */
int compute_after_write(int, int);
int main(void);

int compute_after_write(int x, int delta)
{
  int y;
  register int $61;
  y = 0;
  $61 = x;
  x = x + delta;
  y = $61;
  return y;
}

int main(void)
{
  int r;
  register int $62;
  $62 = compute_after_write(7, 99);
  r = $62;
  if (r == 106) {
    return 0;
  }
  return 1;
  return 0;
}
