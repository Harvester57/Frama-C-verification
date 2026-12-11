/* Benchmark 06 (cdiv): Floor average of two bounded non-negative integers. */
#include <stdint.h>

/*@
  requires 0 <= a <= 1000000;
  requires 0 <= b <= 1000000;
  terminates \true;
  assigns \nothing;
  ensures \result == (a + b) / 2;
  ensures (a <= b) ==> (a <= \result <= b);
  ensures (b <= a) ==> (b <= \result <= a);
*/
int32_t avg_floor_div(int32_t a, int32_t b) {
  return (a + b) / 2;
}
