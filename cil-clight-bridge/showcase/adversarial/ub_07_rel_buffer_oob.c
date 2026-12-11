/* Adversarial UB-07: Off-by-one relational buffer-length write (i <= n).
   Tests fail-closed rejection of pointer-plus-length out-of-bounds access.
   Expected gate: ub_and_spec_gate (no binary produced). */
#include <stddef.h>
#include <stdint.h>

static void bad_fill(uint8_t *dst, size_t n) {
  size_t i;
  for (i = 0U; i <= n; i = i + 1U) {
    dst[i] = 0x5AU;
  }
}

int main(void) {
  uint8_t buf[16];
  bad_fill(buf, 16U);
  return (int)buf[0];
}
