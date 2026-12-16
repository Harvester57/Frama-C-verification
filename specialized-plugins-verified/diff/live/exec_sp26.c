#include <stdio.h>

int main(void) {
  int iters = 0;
  for (int i = 10; i + 5 > 0; i--) {
    iters++;
  }
  printf("iters=%d\n", iters);
  return 0;
}
