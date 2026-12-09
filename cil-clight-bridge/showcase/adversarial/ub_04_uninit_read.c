/* Adversarial UB-04: Uninitialized local variable read.
   Expected gate: ub_and_spec_gate (no binary produced). */
#include <stdint.h>

int main(void) {
  int32_t x;
  int32_t y = x + 1;
  return y == 0 ? 0 : 1;
}
