/* Adversarial Multi-TU 06 (TU B): clean caller TU paired with a forged
   symbol-table ID collision fixture to test Rocq check_id_bijection.
   Expected gate: bridge_gate, diagnostic: CrossTuInterfaceMismatch. */
#include <stdint.h>

extern int32_t helper_a(int32_t x);

int main(void) {
  int32_t r = helper_a(0);
  return r - 1;
}
