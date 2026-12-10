/* Adversarial Multi-TU 06 (TU A): clean helper TU paired with a forged
   symbol-table ID collision fixture to test Rocq check_id_bijection. */
#include <stdint.h>

int32_t helper_a(int32_t x) {
  return x + 1;
}
