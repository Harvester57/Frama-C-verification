/* Live candidate R4/N2 (symbolic locations): the key *u is written, then
   realloc invalidates the old block (u becomes indeterminate). Reading *u
   afterwards is UB whenever realloc succeeds. */
#include <stdlib.h>
volatile int nd;
int main(void) {
  int *t = malloc(sizeof(int));
  if (!t) return 0;
  int *u = t;
  *u = 1;
  int *v = realloc(t, 2 * sizeof(int));
  if (!v) return 0;
  int w = *u; /* READ */
  free(v);
  return w;
}
