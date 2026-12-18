/* Concrete C99 witness for INIT-05 (#66): direct recursion terminates and sets res = 2. */
#include <stdio.h>

int res = 0;
void f(int n, int *px, int **pp) {
  int x = n;
  int *p = 0;
  if (n == 2) {
    f(1, &x, &p);
    res = *p;
  } else if (n == 1) {
    *pp = px;
  }
}
int main(void) {
  f(2, 0, 0);
  printf("res=%d\n", res);
  return 0;
}
