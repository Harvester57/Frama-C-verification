/* Adversarial Bridge-37: Two unsequenced volatile reads in a single binary
   expression (`read_mmio(&g_mmio_a) + read_mmio(&g_mmio_b)` where each helper
   loads `*vp` from a volatile MMIO pointer, modeling the `mbedtls_ct_compiler_opaque`
   dual-volatile hazard). Under C99 6.5p3, operand evaluation order is
   unspecified and reordering two volatile accesses changes observable I/O.
   Tier C safe eval-order refinements MUST keep dual unsequenced volatile
   reads strictly rejected with EvalOrderSideEffectHazard (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: EvalOrderSideEffectHazard. */
#include <stdint.h>

static volatile uint32_t g_mmio_a = 10u;
static volatile uint32_t g_mmio_b = 20u;

static uint32_t read_mmio(volatile uint32_t *vp) {
  return *vp;
}

int main(void) {
  uint32_t sum = read_mmio(&g_mmio_a) + read_mmio(&g_mmio_b);
  if (sum == 30u) {
    return 0;
  }
  return 1;
}
