/* Adversarial Cross-02: riscv64-linux target paired with wrong gcc_x86_64 signed-char machdep.
   Expected gate: bridge_gate, diagnostic: MachdepMismatch. */
#include <stdint.h>

int main(void) {
  char c = 1;
  int32_t x = (int32_t)c;
  return x - 1;
}
