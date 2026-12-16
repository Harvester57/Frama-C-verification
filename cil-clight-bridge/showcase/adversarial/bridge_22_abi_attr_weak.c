/* Adversarial Bridge-22: ABI/linkage-altering __attribute__((weak)) must be
   rejected fail-closed (only benign non-ABI attributes are permitted).
   Expected gate: bridge_gate, diagnostic: ExportCilError. */
#include <stdint.h>

__attribute__((weak)) int32_t weak_fn(int32_t x) {
  return x + 1;
}

int main(void) {
  int32_t v = weak_fn(5);
  return v - v;
}
