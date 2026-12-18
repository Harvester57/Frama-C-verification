/* Adversarial Bridge-27: Implicit narrowing/truncating cast mismatch in
   pointer arithmetic (`*(buf + idx)` in Frama-C vs `*(buf + (uint8_t)idx)` in
   CompCert). Tier B widening-promotion stripping must only remove
   value-preserving narrow-to-int promotions, never narrowing truncations.
   Expected gate: bridge_gate, diagnostic: ImplicitCastMismatch. */
#include <stdint.h>

static uint8_t read_elem(const uint8_t *buf, int32_t idx) {
#ifdef __COMPCERT__
  return *(buf + (uint8_t)idx);
#else
  return *(buf + idx);
#endif
}

int main(void) {
  uint8_t arr[4] = { 10u, 20u, 30u, 40u };
  uint8_t v = read_elem(arr, 2);
  if (v == 30u) {
    return 0;
  }
  return 1;
}
