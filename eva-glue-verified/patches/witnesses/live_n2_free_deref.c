/* Live candidate R4/N2 (symbolic locations), free variant of
   live_n2_realloc.c (the #59 class with a *u key instead of t[i]). Reading
   *u after free(t) is UB when nd != 0. */
#include <stdlib.h>
volatile int nd;
int main(void) {
  int *t = malloc(sizeof(int));
  if (!t) return 0;
  int *u = t;
  *u = 1;
  if (nd) free(t);
  int w = *u; /* READ */
  return w;
}
