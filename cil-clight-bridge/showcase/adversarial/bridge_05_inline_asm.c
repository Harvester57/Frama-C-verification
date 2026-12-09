/* Adversarial Bridge-05: Unmodeled inline assembly statement.
   Expected gate: bridge_gate, diagnostic: UnsupportedAsmOrGnuExt. */
#include <stdint.h>

int main(void) {
  int32_t x = 1;
  __asm__ volatile ("nop");
  return x - 1;
}
