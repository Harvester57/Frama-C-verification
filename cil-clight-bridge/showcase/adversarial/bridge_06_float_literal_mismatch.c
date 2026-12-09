/* Adversarial Bridge-06: Signed zero (-0.0 vs +0.0) float literal divergence.
   Frama-C verifies -0.0 (0x8000000000000000), CompCert sees +0.0 (0x0).
   Expected gate: bridge_gate, diagnostic: FloatLiteralMismatch. */
#include <stdint.h>

int main(void) {
#ifdef __COMPCERT__
  double z = 0.0;
#else
  double z = -0.0;
#endif
  int32_t res = 0;
  if (z > 1.0) {
    res = 1;
  }
  return res;
}
