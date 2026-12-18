/* Adversarial Bridge-39: Loop containing a `break` where the trailing
   statement after the loop (`g_after = acc;`) is dropped in Clight.
   Tier C dead-after-infinite-loop elimination MUST only drop trailing code
   after break-free infinite loops and MUST reject dropped code after loops
   containing `break` with ControlFlowMismatch (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: ControlFlowMismatch. */
#include <stdint.h>

static int32_t g_after = 0;

static void run_loop_with_break(int32_t n) {
  int32_t acc = 0;
  while (1) {
    acc = acc + 1;
    if (acc >= n) {
      break;
    }
  }
  g_after = acc;
}

int main(void) {
  run_loop_with_break(3);
  if (g_after == 3) {
    return 0;
  }
  return 1;
}
