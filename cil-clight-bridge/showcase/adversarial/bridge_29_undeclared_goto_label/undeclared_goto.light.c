/* Adversarial Bridge-29: Tampered Clight with undeclared goto target
   `goto ghost;` (no `ghost:` label declared in `step_with_goto`) vs valid
   forward `goto done;` in CIL. Tier B label/goto validation must reject
   fail-closed with ControlFlowMismatch (0 binary emitted). */
int step_with_goto(int);
int main(void);
int step_with_goto(int x)
{
  int res;
  res = 0;
  if (x > 0) {
    res = x + 1;
    goto ghost;
  }
  res = 1;
  done:
  return res;
}

int main(void)
{
  int r1;
  int r2;
  register int $66;
  register int $65;
  register int $64;
  $64 = step_with_goto(41);
  r1 = $64;
  $65 = step_with_goto(0);
  r2 = $65;
  if (r1 == 42) {
    $66 = (_Bool) (r2 == 1);
  } else {
    $66 = 0;
  }
  if ($66) {
    return 0;
  }
  return 1;
  return 0;
}
