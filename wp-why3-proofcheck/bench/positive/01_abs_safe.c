/* Benchmark 01 (cint): Overflow-safe absolute value of signed 32-bit integer. */
#include <stdint.h>

/*@
  requires -2147483647 <= x <= 2147483647;
  terminates \true;
  assigns \nothing;
  ensures \result >= 0;
  ensures \result == x || \result == -x;
*/
int32_t abs_safe(int32_t x) {
  if (x < 0) {
    return -x;
  }
  return x;
}
