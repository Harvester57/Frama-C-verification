/* Control: uint64_t (rank 7) and float (rank 9) have distinct ranks and verify cleanly. */
#include <stdint.h>
/*@ requires \valid(p) && \valid(q) && \separated(p, q);
    requires *p == 1 && *q == 2.0f;
    ensures *p == 1 && *q == 2.0f;
*/
void f(uint64_t *p, float *q, uint64_t *r) {
    if (r != p && r != q) *r = 3;
}
