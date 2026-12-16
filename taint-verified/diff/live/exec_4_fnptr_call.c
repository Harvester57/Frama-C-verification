#include <stdio.h>

static int out;
static void f1(void) { out = 1; }
static void f2(void) { out = 2; }

static int run(int secret) {
  void (*fp)(void) = secret ? f1 : f2;
  out = 0;
  fp();
  return out;
}

int main(void) {
  printf("out0=%d out1=%d\n", run(0), run(1));
  return 0;
}
