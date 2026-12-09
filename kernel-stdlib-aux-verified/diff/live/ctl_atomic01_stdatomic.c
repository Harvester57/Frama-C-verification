#include <stdatomic.h>

int main(void) {
  atomic_uint u = 7;
  int nonneg = (atomic_load(&u) >= 0);
  /*@ assert ctl_unsigned_load: nonneg == 1; */
  return nonneg ? 0 : 1;
}
