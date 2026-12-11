/* Benchmark 05 (cdiv): Non-negative signed division and remainder invariants. */
#include <stdint.h>

/*@
  requires 0 <= a <= 100000;
  requires 1 <= b <= 1000;
  requires \valid(q_out) && \valid(r_out) && \separated(q_out, r_out);
  terminates \true;
  assigns *q_out, *r_out;
  ensures *q_out == a / b;
  ensures *r_out == a % b;
  ensures 0 <= *q_out <= a;
  ensures 0 <= *r_out < b;
  ensures (*q_out) * b + (*r_out) == a;
*/
void div_mod_bounds(int32_t a, int32_t b, int32_t *q_out, int32_t *r_out) {
  *q_out = a / b;
  *r_out = a % b;
}
