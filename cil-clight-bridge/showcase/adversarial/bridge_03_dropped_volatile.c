/* Adversarial Bridge-03: Dropped volatile qualifier between Frama-C and CompCert.
   Simulates a compiler-guarded macro/header dropping volatile under CompCert.
   Expected gate: bridge_gate, diagnostic: VolatileMismatch. */
#include <stdint.h>

#ifdef __COMPCERT__
int32_t mmio_reg = 0;
#else
volatile int32_t mmio_reg = 0;
#endif

int main(void) {
  mmio_reg = 7;
  int32_t v = mmio_reg;
  int32_t res = 0;
  if (v == 7) {
    res = 0;
  }
  return res;
}
