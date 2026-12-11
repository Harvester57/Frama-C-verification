/* Benchmark 02 (cint): Integer clamping into [lo, hi]. */
#include <stdint.h>

/*@
  requires lo <= hi;
  terminates \true;
  assigns \nothing;
  ensures lo <= \result <= hi;
  ensures (lo <= x <= hi) ==> \result == x;
  ensures x < lo ==> \result == lo;
  ensures x > hi ==> \result == hi;
*/
int32_t clamp_int(int32_t x, int32_t lo, int32_t hi) {
  if (x < lo) {
    return lo;
  }
  if (x > hi) {
    return hi;
  }
  return x;
}
