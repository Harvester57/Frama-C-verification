/* Adversarial Bridge-38: Variadic function definition (`int sum(int n, ...)`)
   using `va_start`. Variadics remain strictly fail-closed in Tier C (no
   `cc_vararg` relaxation): `export_cil_sexp.ml` MUST reject variadic function
   types / `TBuiltin_va_list` with ExportCilError (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: ExportCilError. */
#include <stdarg.h>
#include <stdint.h>

int sum_variadic(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int first = 0;
  if (n > 0) {
    first = va_arg(ap, int);
  }
  va_end(ap);
  return first;
}

int main(void) {
  int r = sum_variadic(1, 0);
  return r;
}
