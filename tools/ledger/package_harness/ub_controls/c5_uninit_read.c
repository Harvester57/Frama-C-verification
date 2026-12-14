#include <stdio.h>
#include <stdlib.h>
int main(void) {
  int *p = malloc(sizeof *p);
  if (!p) return 1;
  if (*p == 42)
    puts("equal");
  free(p);
  return 0;
}
