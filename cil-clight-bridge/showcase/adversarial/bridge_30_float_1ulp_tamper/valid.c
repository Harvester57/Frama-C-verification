/* Adversarial Bridge-30: 1-ULP LSB tampering in a double global initializer
   (4503599627370496.0 = 0x4330000000000000 = 4841369599423283200 in CIL vs
   4503599627370497.0 = 0x4330000000000001 = 4841369599423283201 in Clight).
   Tier C bit-exact IEEE-754 float validation MUST reject any 1-ULP drift with
   GlobalInitMismatch (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: GlobalInitMismatch. */
#include <stdint.h>

const double g_bias = 4503599627370496.0;

int main(void) {
  double x = g_bias;
  if (x > 0.0) {
    return 0;
  }
  return 1;
}
