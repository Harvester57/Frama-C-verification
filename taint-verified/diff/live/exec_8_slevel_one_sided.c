#include <stdio.h>

static int run_x(int secret) {
  int x = 0, y = 0;
  int *p = &x;
  if (secret) {
    p = &y;
  }
  *p = 42;
  return x;
}

int main(void) {
  printf("x0=%d x1=%d\n", run_x(0), run_x(1));
  return 0;
}
