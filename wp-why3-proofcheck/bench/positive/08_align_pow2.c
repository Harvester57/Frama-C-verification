/* Benchmark 08 (cbits): Power-of-2 alignment mask and shift extraction bounds. */
#include <stdint.h>

/*@
  terminates \true;
  assigns \nothing;
  ensures 0 <= \result <= 7;
*/
uint32_t align_rem_8(uint32_t x) {
  return x & 7U;
}

/*@
  requires 0 <= x <= 65535;
  terminates \true;
  assigns \nothing;
  ensures 0 <= \result <= 255;
*/
uint32_t high_byte_u16(uint32_t x) {
  return (x >> 8U) & 0xFFU;
}
