/* Adversarial UB-07 (WP): UB-free C99 function with a false ACSL postcondition.
   Tested under --wp; must fail closed at ub_and_spec_gate with 0 binaries emitted. */
#include <stdint.h>

/*@
  requires 0 <= x <= 100;
  terminates \true;
  assigns \nothing;
  ensures \result > x + 10;
*/
int32_t unsound_increment(int32_t x) {
  return x + 1;
}

/*@ terminates \true; */
int main(void) {
  int32_t v = unsound_increment(10);
  return v == 11 ? 0 : 1;
}
