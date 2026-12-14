/* GH #203 driver (package 188, case index): the package's file with a
   printf of a and c.  nd is 0 natively; -DCASE_oob sets it to 1, so that
   oob() reads tab[5], outside tab (C11 6.5.6p8, undefined).  Frama-C reads
   nd as volatile, any value, in both.  Under -constfold,
   Substitute_const_globals replaces tab[j], m2[1][j] and tab[5] by 0. */
#include <stdio.h>

const int tab[3] = { 10, 20, 30 };
const int m2[2][2] = { { 1, 2 }, { 3, 4 } };
#ifdef CASE_oob
volatile int nd = 1;
#else
volatile int nd;
#endif

int oob(void) { return tab[5]; }

int main(void) {
  int j = 1;
  int a = tab[j];
  int c = m2[1][j];
  printf("a = %d c = %d\n", a, c);
  fflush(stdout);
  if (nd) return oob();
  return 0;
}
