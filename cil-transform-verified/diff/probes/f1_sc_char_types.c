#include <stdio.h>
int main(void){
  unsigned char u = 200; signed char s = -100;
  int r1 = u && s;
  int r2 = (u > 100) ? s : u;
  unsigned r3 = (s < 0) ? s : u;
  long long r4 = (s < 0) ? (unsigned)s : 1LL;
  unsigned long long r5 = 1 ? -1 : 0ULL;
  printf("%d %d %u %lld %llu\n", r1, r2, r3, r4, r5);
  return 0;
}
