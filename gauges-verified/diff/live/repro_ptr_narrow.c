#include <stdint.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define REACH(id) Frama_C_show_each_##id(0)
#else
#include <stdio.h>
#define REACH(id) printf("reached " #id "\n")
#endif
char a[16];
int main(void) {
  char *p = a + 3;
  unsigned char e = (unsigned char)(uintptr_t)p;
  unsigned long u = e;
  if (u == (uintptr_t)p) {
    REACH(same);
  } else {
    REACH(diff);
  }
  REACH(end);
  return 0;
}
