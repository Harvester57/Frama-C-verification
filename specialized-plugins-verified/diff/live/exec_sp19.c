#include <stdio.h>

#ifndef G_VAL
#define G_VAL 1
#endif

static int g = G_VAL;

static int f(void) {
  int a[2] = { g, 0 };
  return a[0];
}

int main(void) {
  printf("f=%d\n", f());
  return 0;
}
