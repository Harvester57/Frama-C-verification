#include <stdio.h>
volatile int v = 3;
int g = 0, h = 0, x = 0;

void f(void) {
  x = 1;
}

int main(void) {
  h = v;
  g = v;
  f();
  g = 0;
  g = v;
  f();
  printf("g=%d x=%d\n", g, x);
  return 0;
}
