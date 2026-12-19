/* Adversarial Bridge-31: Tampered Clight replacing `builtin volatile store`
   (KSVolatileStore) on volatile struct field `g_dev.ctrl` with a plain
   non-volatile assignment `g_dev.ctrl = v;` (KSAssign).
   Rocq validation must reject with VolatileMismatch. */
struct MmioDev;
struct MmioDev {
  unsigned int volatile ctrl;
  unsigned int status;
};

unsigned int next_ctrl(unsigned int);
int main(void);
struct MmioDev g_dev = { 0, 0, };

unsigned int next_ctrl(unsigned int x)
{
  return x + 1U;
}

int main(void)
{
  unsigned int v;
  unsigned int cur;
  register unsigned int volatile $67;
  register unsigned int $66;
  $66 = next_ctrl(6U);
  v = $66;
  g_dev.ctrl = v;
  $67 = builtin volatile load int32(&g_dev.ctrl);
  cur = $67;
  if (cur == 7U) {
    return 0;
  }
  return 1;
  return 0;
}
