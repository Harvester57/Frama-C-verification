/* Control for BMEM-02 (#50): Frama_C_is_base_aligned(&x, 4) with non-zero alignment. */
#include <__fc_builtin.h>

int Frama_C_is_base_aligned(const void *p, size_t align);

int aligned = -1;

int main(void) {
  int x = 1;
  aligned = Frama_C_is_base_aligned(&x, 4);
  return aligned;
}
