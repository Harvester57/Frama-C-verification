#include <stdio.h>
volatile int idx = 4;
int main(void) {
  int a[4] = {1, 2, 3, 4};
  printf("%d\n", a[idx]);
  return 0;
}
