#include <stdio.h>
int main(void) {
  unsigned char c = 2;
  /*@ check c1: (_Bool)c == 1; */
  /*@ check wrong: (_Bool)c == 2; */
  printf("b=%d\n", (int)(_Bool)c);
  return 0;
}
