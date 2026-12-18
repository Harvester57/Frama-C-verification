/* Concrete C99 witness for BMEM-07 (#55): realloc preserves *p = 42. */
#include <stdio.h>
#include <stdlib.h>

int main(void) {
  int *p = malloc(sizeof(int));
  if (!p) return 1;
  *p = 42;
  int *q = realloc(p, 2 * sizeof(int));
  if (!q) {
    free(p);
    return 1;
  }
  int res = *q;
  int reached = 1;
  free(q);
  printf("res=%d reached=%d\n", res, reached);
  return 0;
}
