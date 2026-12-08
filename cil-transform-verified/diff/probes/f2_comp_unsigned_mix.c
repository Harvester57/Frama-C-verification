#include <stdio.h>
int main(void){
  unsigned u = 5; int i = -3;
  u += i; printf("%u ", u);
  i += u; printf("%d ", i);
  unsigned short us = 1; us -= 2; printf("%u ", us);
  int x = 10; x %= -3; printf("%d ", x);
  int y = -10; y /= 3u; printf("%d ", y);
  long long ll = -1; ll >>= 1; printf("%lld ", ll);
  unsigned char uc = 1; uc <<= 9; printf("%u ", uc);
  short sh = -1; sh >>= 3; printf("%d ", sh);
  unsigned char a = 0x80; a >>= 7; int rr = (a <<= 7) ; printf("%d %d\n", a, rr);
  return 0;
}
