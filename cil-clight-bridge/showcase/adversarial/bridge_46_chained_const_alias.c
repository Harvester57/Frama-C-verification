/* Adversarial Bridge-46: Unsequenced chained constant assignment through
   overlapping local pointers (`*p = (*q = 1)` where `p = &x` and
   `q = (char *)&x + 1`). Evaluation order changes the stored bytes
   (`0x00000001` vs `0x00000101`), so `is_safe_chained_const_assign` MUST reject
   non-disjoint `Mem` destinations fail-closed.
   Expected gate: bridge_gate, diagnostic: EvalOrderSideEffectHazard. */
#include <stdint.h>

int main(void) {
  int x = 0;
  int *p = &x;
  char *q = (char *)&x + 1;
  *p = (*q = 1);
  return (x != 0) ? 0 : 1;
}
