#include <stdio.h>
volatile double d = 1e20;
int main(void) {
  int x = (int)d;
  printf("%d\n", x);
  return 0;
}
