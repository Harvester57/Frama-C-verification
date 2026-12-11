/* Adversarial Bridge-15: Valid C source paired with a .light.c referencing
   an undeclared CompCert temporary ($99), which parse_clight.ml must reject
   fail-closed with `parse_clight:` instead of defaulting to signed int.
   Expected gate: bridge_gate, diagnostic: ParseClightError. */
#include <stdint.h>

int main(void) {
  int32_t x = 0;
  return x;
}
