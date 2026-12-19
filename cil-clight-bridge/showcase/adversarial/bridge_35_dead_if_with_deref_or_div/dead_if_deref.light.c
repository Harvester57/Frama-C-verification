/* Adversarial Bridge-35: Tampered Clight injecting a dead short-circuit
   `if (x == 0) { $61 = (_Bool) (*p != 0); } else { $61 = 0; }` (pointer
   dereference `*p` inside branch writing dead temp `$61`) while CIL has skip
   (`return x;`). Tier C dead total KSIf elimination (FreeRTOS configASSERT)
   must reject any dead KSIf containing a pointer dereference or division
   with ControlFlowMismatch. */
int keep_value(int *, int);
int main(void);

int keep_value(int *p, int x)
{
  register int $61;
  if (x == 0) {
    $61 = (_Bool) (*p != 0);
  } else {
    $61 = 0;
  }
  return x;
}

int main(void)
{
  int v;
  int r;
  register int $63;
  v = 7;
  $63 = keep_value(&v, 0);
  r = $63;
  return r;
  return 0;
}
