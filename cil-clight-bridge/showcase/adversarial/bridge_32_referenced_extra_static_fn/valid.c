/* Adversarial Bridge-32: Extra/missing static helper function that IS
   referenced (called by main) rather than unreferenced dead code.
   Tier C unreferenced-static-helper allowance MUST only waive genuinely
   unreferenced, unexported static helpers and MUST reject referenced or
   public functions with ControlFlowMismatch (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: ControlFlowMismatch. */
#include <stdint.h>

static int32_t used_helper(int32_t x) {
  return x + 1;
}

int main(void) {
  int32_t r = used_helper(41);
  if (r == 42) {
    return 0;
  }
  return 1;
}
