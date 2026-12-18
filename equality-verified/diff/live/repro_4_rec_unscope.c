#include <stdio.h>
volatile int v;
int out_diff;
void f(int n, int *p) {
  int x = v ? 1 : 2;
  int y = x;
  if (n > 0) {
    f(n - 1, &x);
    out_diff = x - y;
    /*@ assert out_diff != 0; */
    printf("out_diff=%d\n", out_diff);
  } else {
    *p = 99;
  }
}
int main(void) {
  int dummy = 0;
  f(1, &dummy);
  return 0;
}
