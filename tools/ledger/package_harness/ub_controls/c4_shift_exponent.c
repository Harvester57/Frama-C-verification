#include <stdio.h>
volatile int s = 40;
int main(void) {
  int x = 1 << s;
  printf("%d\n", x);
  return 0;
}
