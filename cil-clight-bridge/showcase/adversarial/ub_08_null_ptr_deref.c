/* Adversarial UB-08: Unchecked nullable pointer dereference on stream path.
   Mirrors optional plaintext pointer m without the non-null guard.
   Expected gate: ub_and_spec_gate (no binary produced). */
#include <stddef.h>
#include <stdint.h>

static void bad_xor(uint8_t *out, const uint8_t *in_opt, size_t n) {
  size_t i;
  for (i = 0U; i < n; i = i + 1U) {
    out[i] = in_opt[i] ^ 0xFFU;
  }
}

int main(void) {
  uint8_t out[8];
  bad_xor(out, (const uint8_t *)0, 8U);
  return (int)out[0];
}
