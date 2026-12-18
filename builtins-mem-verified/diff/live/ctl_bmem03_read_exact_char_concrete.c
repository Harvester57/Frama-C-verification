/* Control for BMEM-03 (#51): concrete offset i = 9 on the same periodic array a[5]. */
#include <string.h>

size_t res_strlen;
size_t res_strnlen;
char *res_strchr;
void *res_memchr;

int main(void) {
  int a[5] = {0x01020300, 0x01020300, 0x01020300, 0x01020300, 0x01020300};
  size_t i = 9;
  res_strlen = strlen((char *)a + i);
  res_strnlen = strnlen((char *)a + i, 10);
  res_strchr = strchr((char *)a + i, 0);
  res_memchr = memchr((char *)a + i, 0, 10);
  return (int)res_strlen;
}
