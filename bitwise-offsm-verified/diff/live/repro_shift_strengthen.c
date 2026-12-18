#include <stdio.h>
#include <stdint.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#endif
int main(void) {
#ifdef __FRAMAC__
  unsigned int nd = Frama_C_unsigned_int_interval(0U, 0xFFFFFFFFU);
#else
  volatile unsigned int nd_v = 0x12345678U;
  unsigned int nd = nd_v;
#endif
  unsigned int s1 = (nd & 0x00FF00FFU) | 0xAA005500U;
  unsigned int s2 = s1 >> 8;
  unsigned char s3 = (unsigned char)s2;
#ifdef __FRAMAC__
  Frama_C_show_each_s2(s2);
  Frama_C_show_each_s3(s3);
#else
  printf("s3=%u\n", (unsigned)s3);
#endif
  return 0;
}
