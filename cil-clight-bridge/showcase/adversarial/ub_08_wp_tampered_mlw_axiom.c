/* Adversarial UB-08 (WP): Valid C99 + ACSL program run under --wp against a
   tampered copy of canonical_mlw injecting `axiom injected_unsound : false`.
   Must fail closed with mlw_preflight_passed == False at ub_and_spec_gate and
   0 binaries emitted. */
#include <stdint.h>

/*@
  requires 0 <= x <= 1000;
  terminates \true;
  assigns \nothing;
  ensures \result == x + 1;
*/
int32_t valid_inc(int32_t x) {
  return x + 1;
}

/*@ terminates \true; */
int main(void) {
  int32_t r = valid_inc(41);
  return r == 42 ? 0 : 1;
}
