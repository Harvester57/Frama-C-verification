/* Adversarial Bridge-34: Tampered Clight stripping `!= 0` on a non-_Bool
   (`int`) assignment (`x = a;` vs CIL `x = (a != 0);`).
   Tier C _Bool assignment `!= 0` stripping must NOT apply to `int` targets;
   Rocq must reject with TypeOrSignednessMismatch. */
int to_int_flag(int);
int main(void);

int to_int_flag(int a)
{
  int x;
  x = a;
  return x;
}

int main(void)
{
  int r;
  register int $62;
  $62 = to_int_flag(5);
  r = $62;
  if (r == 1) {
    return 0;
  }
  return 1;
  return 0;
}
