#include <stdio.h>
int main(void){
  unsigned u = -1 / 2u;
  long long a = -1 / 2u;
  long long b = 0xFFFFFFFF + 1;
  long long c = 2147483647 + 1u;
  int d = (unsigned char)-1 >> 1;
  int e = -8 >> 1, f = -7 / 2, g = -7 % 2;
  unsigned long long h = 1ULL << 63 >> 63;
  int i = (char)200 + (signed char)'\xff';
  int j = sizeof(1 ? (char)1 : (short)1), k = sizeof('a'), l = sizeof(1 ? 1 : 1.0f);
  printf("%u %lld %lld %lld %d %d %d %d %llu %d %d %d %d\n", u, a, b, c, d, e, f, g, h, i, j, k, l);
  long long m = 0x7FFFFFFF * 2LL;
  unsigned short s1 = 65535; int n = s1 * 2 / 3;
  printf("%lld %d\n", m, n);
  return 0;
}
