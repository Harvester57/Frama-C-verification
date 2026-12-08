/* Control for issue 236: 0.5 is exactly representable, the divisor
   alarm is genuinely false and must not be proved. */
double x;
int f(void)
{
  x = 0.5;
  return 10 / (x != 0.5);
}
