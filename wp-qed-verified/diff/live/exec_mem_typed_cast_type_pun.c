#include <stdio.h>
int f(void) {
  int x = 1;
  *(unsigned int *)&x = 2U;
  return x;
}
int main(void) {
  printf("r=%d\n", f());
  return 0;
}
