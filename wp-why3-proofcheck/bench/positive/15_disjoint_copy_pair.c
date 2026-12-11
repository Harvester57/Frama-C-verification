/* Benchmark 15 (memaddr/memory): Disjoint 2-element pointer copy with framing. */
#include <stdint.h>

/*@
  requires \valid(dst + (0 .. 1));
  requires \valid_read(src + (0 .. 1));
  requires \separated(dst + (0 .. 1), src + (0 .. 1));
  terminates \true;
  assigns dst[0], dst[1];
  ensures dst[0] == \old(src[0]);
  ensures dst[1] == \old(src[1]);
*/
void disjoint_copy_pair(int32_t *dst, const int32_t *src) {
  dst[0] = src[0];
  dst[1] = src[1];
}
