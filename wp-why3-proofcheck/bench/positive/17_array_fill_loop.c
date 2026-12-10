/* Benchmark 17 (loops/memory): Bounded byte-array fill with quantified invariant. */
#include <stdint.h>

/*@
  requires 0 <= n <= 64;
  requires \valid(dst + (0 .. n - 1));
  terminates \true;
  assigns dst[0 .. n - 1];
  ensures \forall integer k; 0 <= k < n ==> dst[k] == val;
*/
void array_fill_loop(uint8_t *dst, uint8_t val, int32_t n) {
  int32_t i;
  /*@
    loop invariant 0 <= i <= n;
    loop invariant \forall integer k; 0 <= k < i ==> dst[k] == val;
    loop assigns i, dst[0 .. n - 1];
    loop variant n - i;
  */
  for (i = 0; i < n; i = i + 1) {
    dst[i] = val;
  }
}
