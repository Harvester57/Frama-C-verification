/* #198 variant: dangling pointer returned from a function */
#include <stdlib.h>
volatile int nd;
int x;
int *g(void) {
  int *p = nd ? malloc(sizeof(int)) : &x;
  if (!p) return &x;
  int *q = p;
  if (p != &x) free(p);
  return q;              /* UB when p was malloc'ed */
}
int main(void) { int *r = g(); return r == &x; }
