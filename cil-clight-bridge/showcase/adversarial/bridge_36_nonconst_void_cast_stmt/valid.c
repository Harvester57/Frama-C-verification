/* Adversarial Bridge-36: Non-constant void-cast statement `(void) *p;` in
   CompCert `.light.c`. Tier C parser support for `(void) 0;` -> SSkip MUST
   accept only integer constant literals and MUST reject `(void) *p;` or
   `(void) foo();` fail-closed with ParseClightError (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: ParseClightError. */
#include <stdint.h>

static int32_t read_val(int32_t *p) {
  return *p;
}

int main(void) {
  int32_t v = 42;
  int32_t r = read_val(&v);
  if (r == 42) {
    return 0;
  }
  return 1;
}
