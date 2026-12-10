/* Adversarial Multi-TU 01 (TU B): declares extern scale_val with mismatched UNSIGNED parameter.
   Expected gate: bridge_gate, diagnostic: CrossTuInterfaceMismatch. */
#include <stdint.h>

extern int32_t scale_val(uint32_t x);

int main(void) {
  int32_t r = scale_val(10U);
  return r - 5;
}
