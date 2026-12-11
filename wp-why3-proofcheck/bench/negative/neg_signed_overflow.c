/* Negative Case 02: Missing signed overflow precondition on x + y. */
#include <stdint.h>

/*@
  terminates \true;
  assigns \nothing;
  ensures \result == x + y;
*/
int32_t neg_signed_overflow(int32_t x, int32_t y) {
  return x + y;
}
