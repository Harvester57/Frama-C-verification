/* Adversarial Bridge-31: Volatile struct member store tampered from
   KSVolatileStore into a plain non-volatile KSAssign in Clight.
   Tier C volatile MMIO / call-return vstore support MUST reject any dropped
   volatile store with VolatileMismatch (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: VolatileMismatch. */
#include <stdint.h>

struct MmioDev {
  volatile uint32_t ctrl;
  uint32_t status;
};

static struct MmioDev g_dev = { 0u, 0u };

static uint32_t next_ctrl(uint32_t x) {
  return x + 1u;
}

int main(void) {
  uint32_t v = next_ctrl(6u);
  g_dev.ctrl = v;
  uint32_t cur = g_dev.ctrl;
  if (cur == 7u) {
    return 0;
  }
  return 1;
}
