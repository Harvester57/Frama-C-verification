/* Adversarial Bridge-04: Compound expression evaluation-order side-effect hazard.
   Frama-C emits an UnspecifiedSequence with two effectful calls (inc_a() + inc_b()).
   Expected gate: bridge_gate, diagnostic: EvalOrderSideEffectHazard. */
#include <stdint.h>

int32_t g_counter = 1;

int32_t inc_a(void) {
  g_counter = g_counter + 2;
  return g_counter;
}

int32_t inc_b(void) {
  g_counter = g_counter * 3;
  return g_counter;
}

int main(void) {
  int32_t r = inc_a() + inc_b();
  int32_t out = 0;
  if (r < 0) {
    out = 1;
  }
  return out;
}
