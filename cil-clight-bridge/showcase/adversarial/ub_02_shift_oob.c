/* Adversarial UB-02: Shift amount >= 32 on 32-bit integer.
   Expected gate: ub_and_spec_gate (no binary produced). */
#include <stdint.h>

int main(void) {
  uint32_t x = 1U;
  uint32_t s = 32U;
  uint32_t y = x << s;
  return (int)y;
}
