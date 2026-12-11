/* Benchmark 09 (cbits): ChaCha-style 32-bit word byte-lane extraction and XOR mask. */
#include <stdint.h>

/*@
  terminates \true;
  assigns \nothing;
  ensures 0 <= \result <= 255;
*/
uint32_t extract_byte1(uint32_t w) {
  return (w >> 8U) & 0xFFU;
}

/*@
  requires 0 <= a <= 255;
  requires 0 <= b <= 255;
  terminates \true;
  assigns \nothing;
  ensures 0 <= \result <= 255;
*/
uint32_t xor_byte_lane(uint32_t a, uint32_t b) {
  return (a ^ b) & 0xFFU;
}
