/* Issue 236: Logic_utils.numeric_coerce strips the (double) cast of the
   inexact literal 0.1, so the RTE alarm for the divisor (x != 0.1) is
   built over the exact real 0.1 and WP proves it, although x == 0.1
   holds at runtime and the division traps. */
double x;
int f(void)
{
  x = 0.1;
  return 10 / (x != 0.1);
}
