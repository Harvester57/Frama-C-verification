/* Negative Case 01: Unsound ACSL postcondition (\result > x for return x). */
#include <stdint.h>

/*@
  requires -100 <= x <= 100;
  terminates \true;
  assigns \nothing;
  ensures \result > x;
*/
int32_t neg_unsound_contract(int32_t x) {
  return x;
}
