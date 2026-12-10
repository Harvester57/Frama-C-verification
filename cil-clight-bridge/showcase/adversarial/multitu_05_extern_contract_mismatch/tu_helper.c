/* Adversarial Multi-TU 05 (TU A): clean helper TU. */
#include <stdint.h>

int32_t emit_code(uint32_t x) {
  return (int32_t)(x & 0x7FU);
}
