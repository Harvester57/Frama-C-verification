/* Adversarial Bridge-08: Extra CompCert-only defined global variable.
   Guards against fail-open cl_globals_aligned filtering dropping extra globals.
   Expected gate: bridge_gate, diagnostic: GlobalInitMismatch. */
#include <stdint.h>

int32_t shared_val = 42;

#ifdef __COMPCERT__
int32_t hidden_backdoor_global = 1337;
#endif

int main(void) {
  int32_t x = shared_val;
  int32_t res = 0;
  if (x == 42) {
    res = 0;
  }
  return res;
}
