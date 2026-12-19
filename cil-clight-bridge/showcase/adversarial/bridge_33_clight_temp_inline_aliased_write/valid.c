/* Adversarial Bridge-33: Clight KSSet temp forward-inlining across an
   intervening write (`$61 = x; x = x + delta; y = $61;` in Clight vs
   `x = x + delta; y = x;` in CIL). Tier C single-use KSSet inlining MUST
   refuse to inline across a mutation of a variable read by the inlined
   expression and reject with ControlFlowMismatch (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: ControlFlowMismatch. */
#include <stdint.h>

static int32_t compute_after_write(int32_t x, int32_t delta) {
  int32_t y = 0;
  x = x + delta;
  y = x;
  return y;
}

int main(void) {
  int32_t r = compute_after_write(7, 99);
  if (r == 106) {
    return 0;
  }
  return 1;
}
