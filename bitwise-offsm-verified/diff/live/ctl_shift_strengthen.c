#include <stdint.h>
#include "__fc_builtin.h"
int main(void) {
  unsigned int nd = Frama_C_unsigned_int_interval(0U, 0xFFFFFFFFU);
  unsigned int s1 = (nd & 0x00FF00FFU) | 0xAA005500U;
  unsigned int s2 = s1 >> 8;
  unsigned char s3 = (unsigned char)(s2 & 0xFFU);
  Frama_C_show_each_s3(s3);
  return 0;
}
