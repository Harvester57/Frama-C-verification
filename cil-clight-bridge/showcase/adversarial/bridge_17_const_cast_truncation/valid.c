/* Adversarial Bridge-17: Out-of-range constant cast mismatch
   ((unsigned char) 44 in CIL vs (unsigned char) 300 in Clight).
   Range guards (`int_in_range_of_cl_type` / `z_in_btype_range`) must preserve
   the truncating cast instead of silently retagging 300 to unsigned char,
   causing Rocq validation to reject cleanly with ImplicitCastMismatch.
   Expected gate: bridge_gate, diagnostic: ImplicitCastMismatch. */
#include <stdint.h>

int main(void) {
  uint8_t x = (uint8_t)44;
  return (int)x;
}
