#include <stdio.h>
volatile int v;
int main(void) {
  int a[4] = {10, 20, 30, 40};
  int i = v ? 0 : 1;
  int *p = &a[i];
  i = i + 1;
  int *q = &a[i];
  int eq = (p == q);
  /*@ assert eq == 0; */
  printf("eq=%d\n", eq);
  return eq;
}
