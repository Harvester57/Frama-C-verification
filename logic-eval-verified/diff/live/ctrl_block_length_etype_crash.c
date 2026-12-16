#include <stdio.h>
int a[4];
int main(void) {
  int *p = a;
  /*@ check c: \block_length(p) == 4 * sizeof(int); */
  printf("sz=%d\n", (int)(sizeof a));
  return *p;
}
