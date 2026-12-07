#include <stdlib.h>

void f(int *p) {
  free(p);
  /*@ check fr: \freeable(\at(p, Pre)); */
  /*@ check va: \valid(\at(p, Pre)); */
  /*@ check vr: \valid_read(\at(p, Pre)); */
  /*@ check fr_here: \at(\freeable{Here}(p), Pre); */
}

int main(void) {
  int *q = malloc(sizeof(int));
  if (!q) return 0;
  f(q);
  return 0;
}
