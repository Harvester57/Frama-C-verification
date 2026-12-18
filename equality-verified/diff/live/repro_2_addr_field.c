#include <stdio.h>
struct S { int x; int y; };
volatile int v;
int main(void) {
  struct S s1 = {1, 2}, s2 = {3, 4}, s3 = {5, 6};
  struct S *ptr = v ? &s1 : &s2;
  int *p = &ptr->y;
  ptr = &s3;
  int *q = &ptr->y;
  int eq = (p == q);
  /*@ assert eq == 0; */
  printf("eq=%d\n", eq);
  return eq;
}
