#include <stdio.h>
#include <stdbool.h>
int main(void){
  _Bool b = 0;
  b++; printf("%d ", b);
  b++; printf("%d ", b);
  b--; printf("%d ", b);
  b--; printf("%d ", b);
  b += 2; printf("%d ", b);
  b -= 1; printf("%d ", b);
  b = 5; printf("%d ", b);
  b *= 0.5; printf("%d ", b);
  b = 1; b += 0.25; printf("%d ", b);
  b = 0; b = b - 1; printf("%d ", b);
  int r = b++; printf("%d %d ", r, b);
  b = 0; r = --b; printf("%d %d ", r, b);
  b = 1; b <<= 1; printf("%d ", b);
  b = 1; b >>= 1; printf("%d ", b);
  b = 0; b ^= 2; printf("%d\n", b);
  return 0;
}
