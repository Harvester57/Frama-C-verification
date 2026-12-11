/* Benchmark 03 (cint/cdiv): Overflow-safe midpoint computation lo + (hi - lo) / 2. */
#include <stdint.h>

/*@
  requires 0 <= lo <= hi <= 1000000;
  terminates \true;
  assigns \nothing;
  ensures lo <= \result <= hi;
  ensures \result == lo + (hi - lo) / 2;
*/
int32_t midpoint_no_overflow(int32_t lo, int32_t hi) {
  int32_t diff = hi - lo;
  int32_t half = diff / 2;
  return lo + half;
}
