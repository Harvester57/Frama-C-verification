/* Concrete C99 witness for BMEM-04 (#52): strchr/memchr return non-NULL when p[0] == 'a'. */
#include <stdio.h>
#include <string.h>

int main(void) {
  char buf[2] = {'a', '\0'};
  char *r1 = strchr(buf, 'a');
  void *r2 = memchr(buf, 'a', 2);
  printf("strchr_found=%d memchr_found=%d\n", r1 == buf, r2 == (void *)buf);
  return 0;
}
