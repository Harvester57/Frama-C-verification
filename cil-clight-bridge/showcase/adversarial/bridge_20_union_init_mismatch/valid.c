/* Adversarial Bridge-20: Static union global initializer mismatch
   (u = { .i = 42 } in CIL vs { 43, skip 4 } in Clight). Rocq must reject
   fail-closed with GlobalInitMismatch.
   Expected gate: bridge_gate, diagnostic: GlobalInitMismatch. */
#include <stdint.h>

union U {
  int32_t i;
  double d;
};

union U gu = { .i = 42 };

int main(void) {
  return gu.i - gu.i;
}
