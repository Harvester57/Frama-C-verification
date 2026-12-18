/* Control for BMEM-04 (#52): same strchr/memchr on a normal non-NULL base instead of 0x100. */
#include <string.h>
#include <__fc_builtin.h>

char buf[2];
char *res_strchr;
void *res_memchr;

int main(void) {
  buf[0] = (char)Frama_C_interval('a', 'b');
  buf[1] = '\0';
  res_strchr = strchr(buf, 'a');
  res_memchr = memchr(buf, 'a', 2);
  return res_strchr != 0;
}
