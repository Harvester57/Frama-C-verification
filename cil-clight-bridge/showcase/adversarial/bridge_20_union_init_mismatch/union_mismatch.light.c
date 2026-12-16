/* Adversarial Bridge-20: Tampered static union initializer (43 instead of 42).
   Rocq must reject with GlobalInitMismatch (0 binary emitted). */
union U;
union U {
  int i;
  double d;
};
int main(void);
union U gu = { 43, /* skip 4 */ };
int main(void)
{
  return gu.i - gu.i;
}
