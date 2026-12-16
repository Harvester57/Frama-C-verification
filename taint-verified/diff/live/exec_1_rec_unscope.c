#include <stdio.h>

static int secret;
static int out;

static void rec(int n) {
  int loc = 0;
  if (n > 0) {
    loc = secret;
    rec(n - 1);
    out = loc;
  }
}

int main(void) {
  secret = 0;
  out = -1;
  rec(1);
  int out0 = out;
  secret = 1;
  out = -1;
  rec(1);
  int out1 = out;
  printf("out0=%d out1=%d\n", out0, out1);
  return 0;
}
