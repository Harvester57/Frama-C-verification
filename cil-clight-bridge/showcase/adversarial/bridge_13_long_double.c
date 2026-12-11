/* Adversarial Bridge-13: long double type unsupported by CIL-to-Clight bridge.
   Frama-C gcc_x86_64 accepts long double (FLongDouble), which export_cil_sexp.ml
   must reject fail-closed with `export_cil:` instead of silently mapping
   to 64-bit double.
   Expected gate: bridge_gate, diagnostic: ExportCilError. */
#include <stdint.h>

int main(void) {
  long double x = 1.5L;
  if (x > 1.0L) {
    return 0;
  }
  return 1;
}
