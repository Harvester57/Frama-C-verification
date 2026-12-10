/* Adversarial Multi-TU 05 (TU B): declares whitelisted extern putchar with a
   forged unsigned signature (unsigned int putchar(unsigned int)) instead of
   the audited typed contract int putchar(int).
   Expected gate: bridge_gate, diagnostic: CrossTuInterfaceMismatch. */
#include <stdint.h>

extern int32_t emit_code(uint32_t x);

/*@ assigns \nothing; */
extern uint32_t putchar(uint32_t c);

int main(void) {
  int32_t ch = emit_code(65U);
  uint32_t r = putchar((uint32_t)ch);
  return (r == 0U) ? 0 : 0;
}
