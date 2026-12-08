/* #198 variant: globals, copy into a global */
#include <stdlib.h>
volatile int nd;
int x;
int *gp, *gq, *gr;
int main(void) {
  gp = nd ? malloc(sizeof(int)) : &x;
  if (!gp) return 0;
  gq = gp;
  if (gp != &x) free(gp);
  gr = gq;               /* UB when gp was malloc'ed */
  return 0;
}
