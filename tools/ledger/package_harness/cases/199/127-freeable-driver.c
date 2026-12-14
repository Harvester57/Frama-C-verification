/* GH #127 (package 199, case freeable): after free(p), postcondition
   !\freeable(\old(p)) gets status Invalid and the caller's continuation
   is pruned. The flag after_release is set only on the statement after
   the call; the native run prints it and returns 0 from that path. */
#include <stdio.h>
#include <stdlib.h>

int after_release;

/*@ ensures not_freeable: !\freeable(\old(p)); */
void release(int *p) {
  free(p);
}

int main(void) {
  int *q = malloc(sizeof(int));
  if (!q) return 2;
  release(q);
  /*@ check reached_after_release: \true; */
  after_release = 1;
  printf("after release(q): after_release=%d\n", after_release);
  return 0;
}
