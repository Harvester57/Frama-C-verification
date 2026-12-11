/* Adversarial UB-09: Non-NUL-terminated char buffer scanned as C-string.
   Walking past the end of a non-terminated buffer triggers out-of-bounds read.
   Expected gate: ub_and_spec_gate (no binary produced). */
#include <stdint.h>

static int bad_strlen(const char *s) {
  int n = 0;
  while (*s) {
    s = s + 1;
    n = n + 1;
  }
  return n;
}

int main(void) {
  char raw[4] = { 'A', 'B', 'C', 'D' };
  return bad_strlen(raw);
}
