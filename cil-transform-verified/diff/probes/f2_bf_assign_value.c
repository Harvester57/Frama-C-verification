#include <stdio.h>
struct B { unsigned a : 3; int b : 3; unsigned long long c : 40; };
int main(void){
  struct B s = {0,0,0};
  int v1 = (s.a = 10);
  int v2 = (s.b = 5);
  long long v3 = (s.c = 0x1FFFFFFFFFFLL);
  int v4 = s.a++;
  int v5 = --s.b;
  printf("%d %d %lld %d %d %u %d %llu\n", v1, v2, v3, v4, v5, s.a, s.b, (unsigned long long)s.c);
  long long v6 = (s.c += 1);
  printf("%lld %llu\n", v6, (unsigned long long)s.c);
  return 0;
}
