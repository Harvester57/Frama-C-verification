/* Adversarial Bridge-10: Extra CompCert-only composite (struct) definition.
   Guards against fail-open composite environment alignment dropping extra structs.
   Expected gate: bridge_gate, diagnostic: MachdepMismatch. */
#include <stdint.h>

struct VisibleRec {
  int32_t x;
};

#ifdef __COMPCERT__
struct HiddenCompCertRec {
  int32_t a;
  int32_t b;
};
struct HiddenCompCertRec hidden_rec = { 1, 2 };
#endif

int main(void) {
  struct VisibleRec r;
  r.x = 1;
  int32_t res = 0;
  if (r.x == 1) {
    res = 0;
  }
  return res;
}
