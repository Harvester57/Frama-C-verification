/* Benchmark 13 (memaddr/memory): Pointer swap with separation and assigns framing. */
#include <stdint.h>

/*@
  requires \valid(a) && \valid(b);
  requires \separated(a, b);
  terminates \true;
  assigns *a, *b;
  ensures *a == \old(*b);
  ensures *b == \old(*a);
*/
void swap_separated(int32_t *a, int32_t *b) {
  int32_t tmp = *a;
  *a = *b;
  *b = tmp;
}
