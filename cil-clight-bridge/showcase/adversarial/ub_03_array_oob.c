/* Adversarial UB-03: Out-of-bounds array write.
   Expected gate: ub_and_spec_gate (no binary produced). */
#include <stdint.h>

int main(void) {
  int32_t buf[16];
  int32_t i;
  for (i = 0; i <= 16; i = i + 1) {
    buf[i] = i;
  }
  return buf[0];
}
