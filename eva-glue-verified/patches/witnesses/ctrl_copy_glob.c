#include <stdlib.h>
volatile int nd;
int x;
int *gp, *gq, *gr;
int main(void) {
  gp = nd ? malloc(sizeof(int)) : &x;
  if (!gp) return 0;
  gq = gp;
  gr = gq;
  if (gp != &x) free(gp);
  return 0;
}
