/* Adversarial UB-01: Signed 32-bit integer overflow (INT32_MAX + 1).
   Expected gate: ub_and_spec_gate (no binary produced). */
#include <stdint.h>

int main(void) {
  int32_t x = 2147483647;
  int32_t y = x + 1;
  return y > 0 ? 0 : 1;
}
