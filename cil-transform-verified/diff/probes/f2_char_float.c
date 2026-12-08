#include <stdio.h>
int main(void){
  char c = 100; c += 1.7; printf("%d ", c);
  signed char d = -100; d -= 1.9; printf("%d ", d);
  unsigned char e = 250; e += 3.5; printf("%d ", e);
  short s = 1000; s *= 2.5; printf("%d ", s);
  int i = 7; i /= 0.5; printf("%d ", i);
  int j = 7; j *= 0.3; printf("%d ", j);
  unsigned u = 3; u *= 1.5; printf("%u ", u);
  long long l = 1LL<<53; l += 1.0; printf("%lld ", l);
  int k = 10; k -= 0.1f; printf("%d\n", k);
  return 0;
}
