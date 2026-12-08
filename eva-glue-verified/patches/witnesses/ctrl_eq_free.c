/* control: same program, all reads happen before the free */
#include <stdlib.h>
volatile int nd;
int x;
int main(void) {
  int *p = nd ? malloc(sizeof(int)) : &x;
  if (!p) return 0;
  int *q = p;
  int *r = q;
  int ok = (r == p);
  if (p != &x) free(p);
  return ok;
}
