/* Adversarial Bridge-25: Swapped struct-by-value field layout / offset mismatch
   between Frama-C (`{ int32_t a; int64_t b; }`) and CompCert
   (`{ int64_t b; int32_t a; }`). Composite environment lockstep must reject
   fail-closed with MachdepMismatch (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: MachdepMismatch. */
#include <stdint.h>

struct PairSwap {
#ifdef __COMPCERT__
  int64_t b;
  int32_t a;
#else
  int32_t a;
  int64_t b;
#endif
};

static int64_t sum_pair_swap(struct PairSwap p) {
  return (int64_t)p.a + p.b;
}

int main(void) {
  struct PairSwap p;
  p.a = 12;
  p.b = 30;
  int64_t r = sum_pair_swap(p);
  if (r == 42) {
    return 0;
  }
  return 1;
}
