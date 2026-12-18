#include <stdio.h>
volatile int nd;
int *p;
int *g;
int res;
void rec(int n) {
  int x, y;
  x = 1; y = 1;
  if (n == 0) {
    g = p;
    *g = 7;
    return;
  }
  p = nd ? &x : &y;
  rec(n - 1);
  x = 9; y = 9;
  res = *g;
}
int main(void) {
  rec(1);
  printf("res=%d\n", res);
  /*@ assert reach: \true; */
  return 0;
}
