/* #198 variant: dangling pointer used in a comparison (not a copy);
   the alarm is lost even with -eva-warn-copy-indeterminate=-@all */
#include <stdlib.h>
volatile int nd;
int x;
int main(void) {
  int *p = nd ? malloc(sizeof(int)) : &x;
  if (!p) return 0;
  int *q = p;
  if (p != &x) free(p);
  if (q == &x) return 1; /* UB when p was malloc'ed: q indeterminate */
  return 0;
}
