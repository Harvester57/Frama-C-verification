/* Adversarial Bridge-19: Global pointer-offset initializer mismatch
   (&arr[2] -> offset 8 in CIL vs offset 4 in Clight). Rocq must reject
   fail-closed with GlobalInitMismatch.
   Expected gate: bridge_gate, diagnostic: GlobalInitMismatch. */
#include <stdint.h>

int32_t arr[4] = { 10, 20, 30, 40 };
int32_t *ptr = &arr[2];

int main(void) {
  return *ptr - *ptr;
}
