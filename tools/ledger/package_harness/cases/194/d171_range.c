/* #171: int arr[10], a = arr satisfies \valid(a + (0..9)); f has an empty body.
   ACSL: \separated(s1, s2) iff for all p in s1, q in s2, the byte ranges
   [p, p+sizeof(*p)) and [q, q+sizeof(*q)) are disjoint.
   drop_offset: a+2 covers byte offsets [8,12); (a+5)+(0..) covers [20+4k, 24+4k), k >= 0.
   closed_vset: a+0 covers [0,4); a+(1..) covers [4k, 4k+4), k >= 1.
   Only in-bounds pointers are formed; offsets past the array are computed as
   integers. */
#include <stdint.h>
#include <stdio.h>

void f(int *a) { (void)a; }

int main(void) {
  int arr[10] = { 0 };
  int *a = arr;
  f(a);
  uintptr_t b = (uintptr_t)(void *)a;
  size_t s = sizeof(int);
  printf("sizeof(int)=%zu\n", s);
  printf("a+2: [%ju,%ju)\n", (uintmax_t)((uintptr_t)(void *)(a + 2) - b),
         (uintmax_t)((uintptr_t)(void *)(a + 2) - b + s));
  for (int k = 0; k <= 4; k++)
    printf("(a+5)+%d: [%ju,%ju)\n", k, (uintmax_t)((uintptr_t)(void *)(a + 5 + k) - b),
           (uintmax_t)((uintptr_t)(void *)(a + 5 + k) - b + s));
  printf("drop_offset: min start of (a+5)+(0..) = %zu >= end of a+2 = %zu -> separated: %d\n",
         5 * s, 3 * s, 5 * s >= 3 * s);
  printf("closed_vset: min start of a+(1..) = %zu >= end of a+0 = %zu -> separated: %d\n",
         1 * s, 1 * s, 1 * s >= 1 * s);
  return 0;
}
