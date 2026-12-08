/* Control of bug_hexfloat_single_double_round: an exactly representable
   hexadecimal literal and a decimal literal just above the same midpoint
   (decimal literals are parsed with one rounding). */
#include "show.h"
float a = 0x1.000002p0f;
float b = 1.0000000596046447753906250000000001f;
int main(void)
{
  SHOWF(a, a);
  SHOWF(b, b);
  return 0;
}
