/* Adversarial Bridge-11: Valid C source paired with malformed/dropped-construct
   .light.c input to verify strict fail-closed parsing in parse_clight.ml.
   Expected gate: bridge_gate, diagnostic: ParseClightError. */
#include <stdint.h>

int main(void) {
  int32_t x = 0;
  return x;
}
