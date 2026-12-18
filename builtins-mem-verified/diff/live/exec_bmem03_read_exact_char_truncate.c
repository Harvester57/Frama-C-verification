/* Concrete C99 witness for BMEM-03 (#51): i = 9 on little-endian int a[5] = {0x01020300, ...}. */
#include <stdio.h>
#include <string.h>

int main(void) {
  int a[5] = {0x01020300, 0x01020300, 0x01020300, 0x01020300, 0x01020300};
  size_t i = 9;
  const char *base = (const char *)a;
  size_t len = strlen(base + i);
  const char *p1 = strchr(base + i, 0);
  const char *p2 = (const char *)memchr(base + i, 0, 10);
  printf("len=%zu strchr_off=%ld memchr_off=%ld\n",
         len, (long)(p1 - base), (long)(p2 - base));
  return 0;
}
