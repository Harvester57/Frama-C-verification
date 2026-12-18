#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define DUMP() Frama_C_dump_each()
#else
#define DUMP() ((void)0)
#endif
int src = -1;
int k;
int main(void) {
  k = 1;
  DUMP();
  printf("k=%d src=%d\n", k, src);
  return 0;
}
