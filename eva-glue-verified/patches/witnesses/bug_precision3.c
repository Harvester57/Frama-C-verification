/* #198 exposure through the stock meta-option -eva-precision 3 (which enables
   the equality domain). The 9 independent branches exhaust the slevel (35 at
   precision 3) so states are merged; exact merge point not analysed.
   UB: when p was malloc'ed, r (== q == p) is read after free(p). */
#include <stdlib.h>
volatile int nd;
int x;
int main(void) {
  int c = 0;
  int *p = nd ? malloc(sizeof(int)) : &x;
  if (!p) return 0;
  int *q = p;
  if (nd) c++; if (nd) c++; if (nd) c++; if (nd) c++; if (nd) c++;
  if (nd) c++; if (nd) c++; if (nd) c++; if (nd) c++;
  int *r = q;
  if (p != &x) free(p);
  return c + (r != 0);   /* UB when p was malloc'ed: r indeterminate */
}
