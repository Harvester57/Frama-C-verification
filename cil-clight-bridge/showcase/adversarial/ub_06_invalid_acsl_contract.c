/* Adversarial UB-06: Invalid ACSL postcondition / assertion consolidation.
   Expected gate: ub_and_spec_gate (no binary produced). */
#include <stdint.h>

/*@
  requires 0 <= x <= 10;
  ensures \result > 100;
*/
int32_t broken_contract(int32_t x) {
  return x + 1;
}

int main(void) {
  int32_t r = broken_contract(5);
  return r == 6 ? 0 : 1;
}
