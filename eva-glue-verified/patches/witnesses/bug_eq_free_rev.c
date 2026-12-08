/* #198 witness 1, reversed use order: p is read before q. The restored
   alarm must move to whichever pointer is read first. */
#include <stdlib.h>
volatile int nd;
int x;
int main(void) {
  int *p = nd ? malloc(sizeof(int)) : &x;
  if (!p) return 0;
  int *q = p;
  if (p != &x) free(p);
  int *r = p;            /* UB when p was malloc'ed: p indeterminate */
  int ok = (r == q);
  return ok;
}
