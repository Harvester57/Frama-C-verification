/* INIT-06 / GitHub issue #67 (Soundness):
 * builtins_memory.ml:572 (frama_c_memset hardcodes c_clobbered = bottom, misses ESCAPINGADDR).
 */
#include <string.h>
#include <stdint.h>

uintptr_t global_buf[2];
int main(void) {
  {
    int x = 42;
    int v = (int)(uintptr_t)&x;
    memset(global_buf, v, sizeof(global_buf));
  }
  /*@ assert !\dangling(&global_buf[0]); */
  return 0;
}
