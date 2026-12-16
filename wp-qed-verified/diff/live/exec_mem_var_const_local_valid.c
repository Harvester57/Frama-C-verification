#include <stdio.h>
int main(void) {
  const int x = 1;
  const int *p = &x;
  printf("same=%d val=%d\n", p == &x, *p);
  return 0;
}
