#include <stdio.h>

static int clean = 1;
static int out;
static int a[4];

static void spec_fn(void) { out = clean; }
static void spec_arr(int k) { a[k] = 1; }

int main(void) {
  out = 0;
  if (0) spec_fn();
  int out0 = out;
  out = 0;
  if (1) spec_fn();
  int out1 = out;

  a[1] = 0; a[2] = 0;
  spec_arr(0 ? 1 : 2);
  int a1_0 = a[1];
  a[1] = 0; a[2] = 0;
  spec_arr(1 ? 1 : 2);
  int a1_1 = a[1];
  printf("out0=%d out1=%d a1_0=%d a1_1=%d\n", out0, out1, a1_0, a1_1);
  return 0;
}
