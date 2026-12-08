/* #198 witness with two independent pointer pairs (p1 == q1, p2 == q2),
   each freed on its own branch: cvalue flags both reads; the patched
   verified-equality must flag both too (no equality links q1 and q2). */
#include <stdlib.h>
volatile int nd;
int x, y;
int main(void) {
  int *p1 = nd ? malloc(sizeof(int)) : &x;
  if (!p1) return 0;
  int *q1 = p1;
  int *p2 = nd ? malloc(sizeof(int)) : &y;
  if (!p2) return 0;
  int *q2 = p2;
  if (p1 != &x) free(p1);
  if (p2 != &y) free(p2);
  int *r1 = q1;          /* UB when p1 was malloc'ed */
  int *r2 = q2;          /* UB when p2 was malloc'ed */
  return (r1 != 0) + (r2 != 0);
}
