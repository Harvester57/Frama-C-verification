/* Adversarial Bridge-12: __int128 type unsupported by CIL-to-Clight bridge.
   Frama-C gcc_x86_64 accepts __int128 (IInt128), which export_cil_sexp.ml
   must reject fail-closed with `export_cil:` instead of silently mapping
   to 64-bit integer.
   Expected gate: bridge_gate, diagnostic: ExportCilError. */
#include <stdint.h>

int main(void) {
  __int128 x = 1;
  x = x + 2;
  return (int)x - 3;
}
