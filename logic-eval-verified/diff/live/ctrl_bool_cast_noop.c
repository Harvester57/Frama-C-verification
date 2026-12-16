#include <stdio.h>
int main(void) {
  unsigned int c = 2;
  /*@ check c1: (_Bool)c == 1; */
  printf("b=%d\n", (int)(_Bool)c);
  return 0;
}
