#include <stdio.h>
int main(void){
  unsigned char a = 0xF0;
  int x = ~a;
  unsigned y = ~a;
  int z = -a;
  int sz = (int)sizeof(a + a), sz2 = (int)sizeof(+a), sz3 = (int)sizeof(a ? a : 1L);
  long long w = (unsigned)-1 + 1LL;
  int cmp = -1 < 0u, cmp2 = (unsigned short)-1 > -1, cmp3 = -1L < 1u;
  printf("%d %u %d %d %d %d %lld %d %d %d\n", x, y, z, sz, sz2, sz3, w, cmp, cmp2, cmp3);
  return 0;
}
