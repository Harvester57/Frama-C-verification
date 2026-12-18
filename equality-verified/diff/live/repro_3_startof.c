#include <stdio.h>
volatile int v;
int main(void) {
  int m[3][2] = {{1, 2}, {3, 4}, {5, 6}};
  int i = v ? 0 : 1;
  int *p = m[i];
  i = i + 1;
  int *q = m[i];
  int eq = (p == q);
  /*@ assert eq == 0; */
  printf("eq=%d\n", eq);
  return eq;
}
