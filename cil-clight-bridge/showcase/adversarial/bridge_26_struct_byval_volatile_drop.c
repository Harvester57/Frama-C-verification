/* Adversarial Bridge-26: Dropped volatile qualifier on a struct-by-value field
   between Frama-C (`volatile uint32_t hi`) and CompCert (`uint32_t hi`).
   Composite/type validation must reject fail-closed with VolatileMismatch
   (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: VolatileMismatch. */
#include <stdint.h>

struct RegPair {
#ifdef __COMPCERT__
  uint32_t hi;
  uint32_t lo;
#else
  volatile uint32_t hi;
  uint32_t lo;
#endif
};

static uint32_t mix_reg_pair(struct RegPair p) {
  uint32_t h = p.hi;
  return h ^ p.lo;
}

int main(void) {
  struct RegPair p;
  p.hi = 20u;
  p.lo = 22u;
  uint32_t r = mix_reg_pair(p);
  if (r == 2u) {
    return 0;
  }
  return 0;
}
