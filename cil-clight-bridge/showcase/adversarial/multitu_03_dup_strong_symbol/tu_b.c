/* Adversarial Multi-TU 03 (TU B): duplicate strong definition of shared_fn.
   Expected gate: bridge_gate, diagnostic: DuplicateStrongSymbol. */
#include <stdint.h>

int32_t shared_fn(int32_t x) {
  return x + 2;
}

int main(void) {
  return shared_fn(3) - 5;
}
