/* Adversarial Bridge-29: Undeclared goto label in Clight (`goto ghost;`
   with no matching `ghost:` label) vs valid forward `goto done;` in CIL.
   Tier B label/goto validation must reject fail-closed with
   ControlFlowMismatch (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: ControlFlowMismatch. */
#include <stdint.h>

static int32_t step_with_goto(int32_t x) {
  int32_t res = 0;
  if (x > 0) {
    res = x + 1;
    goto done;
  }
  res = 1;
done:
  return res;
}

int main(void) {
  int32_t r1 = step_with_goto(41);
  int32_t r2 = step_with_goto(0);
  if (r1 == 42 && r2 == 1) {
    return 0;
  }
  return 1;
}
