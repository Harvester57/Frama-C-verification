/* Adversarial Bridge-09: Extra CompCert-only defined function.
   Guards against fail-open cl_fns_aligned filtering dropping extra functions.
   Expected gate: bridge_gate, diagnostic: ControlFlowMismatch. */
#include <stdint.h>

#ifdef __COMPCERT__
int32_t hidden_compcert_fn(int32_t x) {
  return x + 1;
}
#endif

int main(void) {
  int32_t a = 7;
  int32_t b = a + 1;
  int32_t res = 0;
  if (b == 8) {
    res = 0;
  }
  return res;
}
