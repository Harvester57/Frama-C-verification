/* Live candidate R4/N2 (symbolic locations), #59 shape with realloc instead
   of free: t[i] -> p, then p is reallocated on one branch only. Reading
   t[i] afterwards copies an indeterminate pointer when nd != 0 (UB). */
#include <stdlib.h>
volatile int nd;
int *t[2];
int i;
int main(void) {
  i = nd ? 0 : 1;
  int *p = malloc(sizeof(int));
  if (!p) return 0;
  *p = 3;
  t[0] = 0;
  t[1] = 0;
  t[i] = p;
  if (nd) {
    int *q = realloc(p, 2 * sizeof(int));
    if (!q) return 0;
  }
  int *r = t[i]; /* READ */
  return r != 0;
}
