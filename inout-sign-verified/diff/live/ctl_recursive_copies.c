#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define DUMP() Frama_C_dump_each()
#else
#define DUMP() ((void)0)
#endif
int g;
void leaf(int *p) { *p = -7; }
void mid(int *p) {
  int l;
  leaf(&l);
  *p = l;
}
int main(void) {
  int m;
  mid(&m);
  g = m;
  DUMP();
  printf("g=%d\n", g);
  return 0;
}
