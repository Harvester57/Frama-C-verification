#include <stdio.h>
int a[4];
int main(void) {
  int *p = a;
  /*@ check c: \block_length(p) % sizeof(int) == 0; */
  printf("rem=%d\n", (int)(sizeof a % sizeof(int)));
  return *p;
}
