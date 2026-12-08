#include <stddef.h>
#include <stdio.h>
int main(void) {
  int c = (int)(unsigned char)'\x041';
  long long w = (long long)L'\x1234';
  printf("c=%d w=%lld\n", c, w);
  return (c == 65 && w == 4660) ? 1 : 0;
}
