/* Adversarial Bridge-35: Dead Clight KSIf whose condition performs a pointer
   dereference (`*p == 0`) while CIL has no branch (skip).
   Tier C dead total KSIf elimination (FreeRTOS configASSERT) MUST only drop
   memory-free, div/mod/shift-free total expressions and MUST reject any dead
   KSIf with a dereference or division with ControlFlowMismatch (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: ControlFlowMismatch. */
#include <stdint.h>

static int32_t keep_value(int32_t *p, int32_t x) {
  (void)p;
  return x;
}

int main(void) {
  int32_t v = 7;
  int32_t r = keep_value(&v, 0);
  return r;
}
