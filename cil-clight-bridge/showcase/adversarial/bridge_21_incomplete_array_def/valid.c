/* Adversarial Bridge-21: Non-extern incomplete array global definition in
   .light.c (`int bad_arr[0];`) vs valid complete global `int bad_arr[2] = {1, 2};`
   in CIL. Rocq must reject fail-closed with TypeOrSignednessMismatch (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: TypeOrSignednessMismatch. */
#include <stdint.h>

int32_t bad_arr[2] = { 1, 2 };

int main(void) {
  return bad_arr[0] - bad_arr[0];
}
