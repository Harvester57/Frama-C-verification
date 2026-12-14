#include <limits.h>
#include <stdio.h>
volatile int big = INT_MAX;
int main(void) {
  int x = big + 1;
  printf("%d\n", x);
  return 0;
}
