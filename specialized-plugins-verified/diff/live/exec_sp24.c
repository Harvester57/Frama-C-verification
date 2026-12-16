#include <stdio.h>

int main(void) {
  int i = 0;
  int iters = 0;
  while (1) {
    if (i > 10) break;
    iters++;
    i++;
  }
  printf("iters=%d\n", iters);
  return 0;
}
