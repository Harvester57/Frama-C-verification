#include <stdio.h>
struct S { int a[2]; };
int main(void) {
  int raw[3] = {10, 20, 30};
  struct S *p = (struct S *)raw;
  struct S s1 = *p;
  raw[2] = raw[2] + 1;
  struct S s2 = *p;
  printf("eq=%d raw2=%d\n", s1.a[0] == s2.a[0] && s1.a[1] == s2.a[1], raw[2]);
  return 0;
}
