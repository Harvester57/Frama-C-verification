#include <stdio.h>
volatile unsigned nd;
int reached;
int main(void) {
  unsigned u = nd;
  long long m = -(long long)u - 1;
  /*@ check ctl: -(u + 0) - 1 < 0; */
  /*@ assert neg: ~(u + 0) < 0; */
  reached = 1;
  printf("neg=%d reached=%d\n", m < 0, reached);
  return 0;
}
