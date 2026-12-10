/* Benchmark 07 (cbits): Bitmask extraction and nibble range bounds. */
#include <stdint.h>

/*@
  terminates \true;
  assigns \nothing;
  ensures 0 <= \result <= 15;
*/
uint32_t low_nibble(uint32_t x) {
  return x & 0xFU;
}

/*@
  terminates \true;
  assigns \nothing;
  ensures 0 <= \result <= 255;
*/
uint32_t low_byte(uint32_t x) {
  return x & 0xFFU;
}
