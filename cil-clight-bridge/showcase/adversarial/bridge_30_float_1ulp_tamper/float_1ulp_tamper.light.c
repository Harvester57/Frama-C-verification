/* Adversarial Bridge-30: Tampered Clight with 1-ULP LSB mutation in a double
   global initializer (4503599627370497.0 = 0x4330000000000001 = 4841369599423283201
   vs CIL 4503599627370496.0 = 0x4330000000000000 = 4841369599423283200).
   Rocq bit-exact float global validation must reject with GlobalInitMismatch. */
int main(void);
double const g_bias = 4503599627370497.0;

int main(void)
{
  double x;
  x = g_bias;
  if (x > 0.0) {
    return 0;
  }
  return 1;
  return 0;
}
