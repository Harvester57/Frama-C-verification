#include <stdio.h>
struct B { unsigned int u31 : 31; unsigned int u32 : 32; unsigned long long u33 : 33; unsigned short us : 16; };
int main(void){
  struct B b = {0, 0, 0, 0};
  printf("%d %d %d %d\n", (b.u31 - 1) < 0, (b.u32 - 1) < 0, (b.u33 - 1) < 0, (b.us - 1) < 0);
  printf("%d %d\n", (int)sizeof(b.u31 + 0), (int)sizeof(b.u33 + 0));
  b.u31 = 5; long long x = -b.u31; printf("%lld\n", x);
  return 0;
}
