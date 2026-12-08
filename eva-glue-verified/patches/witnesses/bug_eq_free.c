/* #198 witness 1: dangling copy after free on a joined (valid|dangling) state */
#include <stdlib.h>
volatile int nd;
int x;
int main(void) {
  int *p = nd ? malloc(sizeof(int)) : &x;
  if (!p) return 0;
  int *q = p;
  if (p != &x) free(p);
  int *r = q;            /* UB when p was malloc'ed: q indeterminate */
  int ok = (r == p);
  return ok;
}
