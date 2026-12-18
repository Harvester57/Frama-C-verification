#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define DUMP() Frama_C_dump_each()
#else
#define DUMP() ((void)0)
#endif
int g;
void rec(int n, int *p) {
  int l;
  if (n > 0) { rec(n - 1, &l); *p = l; }
  else *p = -7;
}
int main(void) {
  int m;
  rec(2, &m);
  g = m;
  DUMP();
  printf("g=%d\n", g);
  return 0;
}
