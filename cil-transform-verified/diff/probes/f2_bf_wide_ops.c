#include <stdio.h>
struct B { unsigned int u : 32; int s : 31; unsigned int one : 1; int sone : 1; };
int main(void){
  struct B b = {0x7FFFFFFF, 0, 1, 0};
  b.u += 1; printf("%u ", b.u);
  b.s = 0x3FFFFFFF; b.s += 1; printf("%d ", b.s);
  b.one += 1; printf("%u ", b.one);
  b.sone = -1; printf("%d ", b.sone);
  b.sone += 1; printf("%d ", b.sone);
  printf("%d %d ", b.u - 1 < 0, (b.one - 2) < 0);
  long long r2 = (long long)b.u * 2; printf("%lld\n", r2);
  return 0;
}
