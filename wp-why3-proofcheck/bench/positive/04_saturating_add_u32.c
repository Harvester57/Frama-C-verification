/* Benchmark 04 (cint): Saturating 32-bit unsigned integer addition. */
#include <stdint.h>

/*@
  terminates \true;
  assigns \nothing;
  ensures (a + b <= 4294967295) ==> \result == a + b;
  ensures (a + b > 4294967295) ==> \result == 4294967295;
  ensures \result >= a && \result >= b;
*/
uint32_t saturating_add_u32(uint32_t a, uint32_t b) {
  if (a > 4294967295U - b) {
    return 4294967295U;
  }
  return a + b;
}
