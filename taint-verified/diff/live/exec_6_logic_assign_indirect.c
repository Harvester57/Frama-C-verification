#include <stdio.h>

static int run(int secret) {
  int mid = 0;
  if (secret) mid = 1;
  int out = mid;
  return out;
}

int main(void) {
  printf("out0=%d out1=%d\n", run(0), run(1));
  return 0;
}
