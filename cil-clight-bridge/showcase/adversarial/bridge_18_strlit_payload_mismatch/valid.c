/* Adversarial Bridge-18: Read-only string literal payload mismatch between CIL
   ("hello") and Clight ("hellx"). Content-keyed canonical alignment and Rocq
   global validation must reject fail-closed with GlobalInitMismatch.
   Expected gate: bridge_gate, diagnostic: GlobalInitMismatch. */
#include <stdint.h>

int main(void) {
  const char *p = "hello";
  return (int)p[0] - (int)p[0];
}
