#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define ND() Frama_C_interval(0, 1)
#else
static volatile int nd_v = 0;
#define ND() nd_v
#endif
int main(void) {
  int a[4] = {0, 2, 0, 0};
  if (ND()) a[0] = 1;
  int z = a[a[0]];
  a[a[0]] = a[a[0]] + 1;
  int after = a[a[0]];
  int diff = after - z;
  /*@ check diff == 1; */
  printf("diff=%d\n", diff);
  return 0;
}
