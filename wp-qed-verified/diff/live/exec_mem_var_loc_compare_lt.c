#include <stdint.h>
#include <stdio.h>
int x = 1, y = 2;
int main(void) {
  uintptr_t ax = (uintptr_t)&x;
  uintptr_t ay = (uintptr_t)&y;
  printf("both_lt=%d\n", (ax < ay) && (ay < ax));
  return 0;
}
