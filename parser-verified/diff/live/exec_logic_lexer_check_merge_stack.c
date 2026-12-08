#include <stdio.h>
int main(void) {
  int requires = 100;
  int x = 1;
  int cond = (requires - x < 0);
  printf("cond=%d\n", cond);
  return cond == 0 ? 1 : 0;
}
