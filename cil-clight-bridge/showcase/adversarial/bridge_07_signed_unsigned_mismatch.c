/* Adversarial Bridge-07: Implicit/explicit signed-vs-unsigned cast divergence.
   Frama-C verifies signed division, CompCert compiles unsigned cast/division.
   Expected gate: bridge_gate, diagnostic: TypeOrSignednessMismatch. */
#include <stdint.h>

int main(void) {
  int32_t a = 14;
  int32_t b = 2;
#ifdef __COMPCERT__
  uint32_t q = ((uint32_t)a) / ((uint32_t)b);
#else
  int32_t q = a / b;
#endif
  int32_t res = 0;
  if (q == 7) {
    res = 0;
  }
  return res;
}
