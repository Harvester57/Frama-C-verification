/* Benchmark 16 (loops): Bounded array maximum with loop invariant, assigns, and variant. */
#include <stdint.h>

/*@
  requires 1 <= n <= 64;
  requires \valid_read(a + (0 .. n - 1));
  terminates \true;
  assigns \nothing;
  ensures \forall integer k; 0 <= k < n ==> \result >= a[k];
  ensures \exists integer k; 0 <= k < n && \result == a[k];
*/
int32_t array_max_loop(const int32_t *a, int32_t n) {
  int32_t best = a[0];
  int32_t i;
  /*@
    loop invariant 1 <= i <= n;
    loop invariant \forall integer k; 0 <= k < i ==> best >= a[k];
    loop invariant \exists integer k; 0 <= k < i && best == a[k];
    loop assigns i, best;
    loop variant n - i;
  */
  for (i = 1; i < n; i = i + 1) {
    if (a[i] > best) {
      best = a[i];
    }
  }
  return best;
}
