#include <stdio.h>
int main(void) {
  char c = 0;
  unsigned sc = (unsigned)sizeof(c);
  unsigned sp = (unsigned)sizeof(+c);
  unsigned si = (unsigned)sizeof(int);
  printf("sizeof_c=%u sizeof_plus_c=%u sizeof_int=%u\n", sc, sp, si);
  return (sc == 1 && sp == si && sp == 4) ? 1 : 0;
}
