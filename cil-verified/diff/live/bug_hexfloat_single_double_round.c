/* bug_hexfloat_single_double_round: Typed_float.parse_hexadecimal reads a
   hexadecimal literal with float_of_string (binary64) and then rounds the
   double to binary32.  0x1.0000010000000000000001p0f lies just above the
   binary32 midpoint between 1 and 1 + 2^-23: gcc and clang give
   0x1.000002p+0, Frama-C (default path) gives 0x1p+0. */
#include "show.h"
float a = 0x1.0000010000000000000001p0f;
int main(void)
{
  SHOWF(a, a);
  return 0;
}
