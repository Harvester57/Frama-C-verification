/* Adversarial Bridge-34: Stripping `!= 0` on a non-_Bool (`int32_t`)
   assignment (`int32_t x = (a != 0)` in CIL vs `x = a` in Clight).
   Tier C `_Bool` assignment `!= 0` stripping MUST only apply to `_Bool`
   destinations and MUST reject non-_Bool targets (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: TypeOrSignednessMismatch. */
#include <stdint.h>

static int32_t to_int_flag(int32_t a) {
  int32_t x = (a != 0);
  return x;
}

int main(void) {
  int32_t r = to_int_flag(5);
  if (r == 1) {
    return 0;
  }
  return 1;
}
