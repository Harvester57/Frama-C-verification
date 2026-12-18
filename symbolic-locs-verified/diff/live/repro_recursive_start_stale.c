#include <stdio.h>
volatile int nd;
int *p;
int res;
void rec(int n) {
  int x, y;
  if (n == 0) {
    int *q = p;
    *q = 7;
    res = *p;
    return;
  }
  x = 1; y = 1;
  p = nd ? &x : &y;
  *p = 5;
  rec(n - 1);
}
int main(void) {
  rec(1);
  printf("res=%d\n", res);
  /*@ assert reach: res == 7; */
  return 0;
}
