/* Adversarial Bridge-36: Tampered Clight containing a non-constant void-cast
   statement `(void) *p;`. Only `(void) <int-const>` maps to SSkip in Tier C;
   `parse_clight.ml` must reject `(void) *p;` fail-closed with ParseClightError. */
int read_val(int *);
int main(void);

int read_val(int *p)
{
  (void) *p;
  return *p;
}

int main(void)
{
  int v;
  int r;
  register int $62;
  v = 42;
  $62 = read_val(&v);
  r = $62;
  if (r == 42) {
    return 0;
  }
  return 1;
  return 0;
}
