/* Adversarial Bridge-14: Valid C source paired with a malformed .light.c
   containing an unsupported wide string literal L"hello", which parse_clight.ml
   must reject fail-closed with `parse_clight: unsupported string literal`.
   Expected gate: bridge_gate, diagnostic: ParseClightError. */
#include <stdint.h>

int main(void) {
  const char *p = "hello";
  return (int)p[0] - (int)p[0];
}
