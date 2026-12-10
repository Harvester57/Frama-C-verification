/* Adversarial Multi-TU 04 (TU B): calls unwhitelisted unresolved extern function.
   Expected gate: bridge_gate, diagnostic: UnresolvedExtern. */
#include <stdint.h>

extern int32_t helper_ok(int32_t x);

/*@ assigns \nothing; */
extern int32_t unverified_hw_read(int32_t reg);

int main(void) {
  int32_t a = helper_ok(1);
  int32_t b = unverified_hw_read(a);
  return b - b;
}
