#include <stdio.h>

static int g, x;

static void f(int secret_in) {
  g = secret_in;
  x = 1;
}

int main(void) {
  f(0);
  int g0 = g;
  g = 0;
  f(1);
  int g1 = g;
  printf("g0=%d g1=%d x=%d\n", g0, g1, x);
  return 0;
}
