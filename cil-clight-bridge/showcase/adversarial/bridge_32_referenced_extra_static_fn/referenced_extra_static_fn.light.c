/* Adversarial Bridge-32: Tampered Clight omitting the definition of
   `used_helper`, which IS referenced (called by `main`) in CIL.
   Tier C unreferenced-static-helper allowance must NOT waive referenced
   functions; Rocq must reject with ControlFlowMismatch. */
extern int used_helper(int);
int main(void);

int main(void)
{
  int r;
  register int $61;
  $61 = used_helper(41);
  r = $61;
  if (r == 42) {
    return 0;
  }
  return 1;
  return 0;
}
