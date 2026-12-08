/* control: same shape, r is consumed before the free */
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
  int ok = (r != 0);
  if (p != &x) free(p);
  return c + ok;
}
