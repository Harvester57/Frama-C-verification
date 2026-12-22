/* Adversarial Bridge-42 (Tier D2): Variadic function definition using
   `va_list` / `va_start` / `va_arg` / `va_end`. While Tier D supports calls
   to audited external variadic libc prototypes (`AST.cc_vararg`), variadic
   function definitions MUST remain strictly rejected fail-closed with
   0 binaries emitted.
   Expected gate: bridge_gate, diagnostic: ExportCilError. */
#include <stdarg.h>
#include <stdint.h>

static int vararg_def_sum(int count, ...) {
  va_list ap;
  int acc = 0;
  int i = 0;
  va_start(ap, count);
  while (i < count) {
    acc += va_arg(ap, int);
    i++;
  }
  va_end(ap);
  return acc;
}

int main(void) {
  int s = vararg_def_sum(2, 10, 20);
  return (s == 30) ? 0 : 1;
}
