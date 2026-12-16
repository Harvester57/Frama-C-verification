#include <stdio.h>

static int run_loop(int secret) {
  int out = 0;
  int step = 0;
  while (step < 2) {
    if (step == 1) {
      out = 1;
    }
    if (secret) {
      break;
    }
    step++;
  }
  return out;
}

int main(void) {
  printf("out0=%d out1=%d\n", run_loop(0), run_loop(1));
  return 0;
}
