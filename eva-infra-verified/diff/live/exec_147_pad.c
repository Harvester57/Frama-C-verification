#include <stdio.h>
struct S { char c; int i; };
int main(void) {
  struct S a[2];
  a[0].c = 1; a[0].i = 2;
  a[1].c = 3; a[1].i = 4;
  printf("r0=%d r1=%d\n", a[0].c + a[0].i, a[1].c + a[1].i);
  return 0;
}
