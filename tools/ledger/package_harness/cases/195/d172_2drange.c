/* #172: int a[3][4]; ensures \valid(a[2] + (0..11)).
   ACSL: \valid_read(p) needs \offset(p) + sizeof(*p) <= \block_length(p).
   a[2] + 11 has byte offset (2*4 + 11) * sizeof(int) in the block a. */
#include <stddef.h>
#include <stdio.h>

int a[3][4];

void f(void) { a[0][0] = 0; }

int main(void) {
  f();
  size_t s = sizeof(int);
  size_t off_a2 = (size_t)((char *)&a[2][0] - (char *)&a[0][0]);
  size_t last = off_a2 + 11 * s;
  printf("block_length(a)=%zu offset(a[2])=%zu offset(a[2]+11)=%zu end=%zu valid=%d\n",
         sizeof a, off_a2, last, last + s, last + s <= sizeof a);
  printf("first invalid k in a[2]+k: %zu\n", (sizeof a - off_a2) / s);
  return 0;
}
