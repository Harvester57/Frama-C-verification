#include <stdio.h>
int main(void) {
  int x = 1;
  unsigned char *b = (unsigned char *)&x;
  b[0] = 0;
  printf("x=%d\n", x);
  return 0;
}
