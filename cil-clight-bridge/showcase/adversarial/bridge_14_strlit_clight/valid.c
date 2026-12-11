/* Adversarial Bridge-14: Valid C source paired with a .light.c containing an
   unsupported string literal expression, which parse_clight.ml must reject
   fail-closed with `parse_clight:`.
   Expected gate: bridge_gate, diagnostic: ParseClightError. */
#include <stdint.h>

int main(void) {
  int32_t x = 0;
  return x;
}
