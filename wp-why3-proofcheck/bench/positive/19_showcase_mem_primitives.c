/* Benchmark 19 (showcase 05): Memory primitives from cil-clight-bridge/showcase/05_c99_mem_primitives/mem_primitives.c. */
#include <stdint.h>

/*@
  requires 0 <= n <= 1024;
  requires 0 <= offset <= 1024;
  terminates \true;
  assigns \nothing;
  ensures \result == offset + n;
*/
int32_t mem_span_end(int32_t offset, int32_t n) {
  int32_t end_pos = offset + n;
  return end_pos;
}

/*@
  requires 0 <= n <= 64;
  requires \valid(dst + (0 .. n - 1));
  terminates \true;
  assigns dst[0 .. n - 1];
  ensures \forall integer k; 0 <= k < n ==> dst[k] == val;
*/
void fc_memset(uint8_t *dst, uint8_t val, int32_t n) {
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

/*@
  requires 0 <= n <= 64;
  requires \valid_read(a + (0 .. n - 1));
  requires \valid_read(b + (0 .. n - 1));
  terminates \true;
  assigns \nothing;
  ensures \result == 0 <==> (\forall integer k; 0 <= k < n ==> a[k] == b[k]);
*/
int32_t fc_memcmp(const uint8_t *a, const uint8_t *b, int32_t n) {
  int32_t i;
  int32_t diff = 0;
  /*@
    loop invariant 0 <= i <= n;
    loop invariant diff == 0 ==> (\forall integer k; 0 <= k < i ==> a[k] == b[k]);
    loop invariant diff != 0 ==> (\exists integer k; 0 <= k < i && a[k] != b[k]);
    loop assigns i, diff;
    loop variant n - i;
  */
  for (i = 0; i < n; i = i + 1) {
    if (diff == 0) {
      int32_t ai = (int32_t)a[i];
      int32_t bi = (int32_t)b[i];
      if (ai != bi) {
        diff = ai - bi;
      }
    }
  }
  return diff;
}
