/* Adversarial Bridge-01: Machdep / char signedness ABI mismatch.
   Run with `--target aarch64-linux --machdep gcc_x86_64` (signed char vs
   unsigned char target).
   Expected gate: bridge_gate, diagnostic: MachdepMismatch. */
#include <stdint.h>

int main(void) {
  char c = 1;
  int32_t x = (int32_t)c;
  return x - 1;
}
