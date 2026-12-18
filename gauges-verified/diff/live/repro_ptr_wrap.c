#include <stdint.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define REACH(id) Frama_C_show_each_##id(0)
#else
#include <stdio.h>
#define REACH(id) printf("reached " #id "\n")
#endif
int main(void) {
  char *p = (char *)16;
  int i = 0;
  for (i = 0; i < 300; i++) {
    p -= 1;
  }
  if ((uintptr_t)p > 100) {
    REACH(wrapped);
  } else {
    REACH(small);
  }
  REACH(end);
  return 0;
}
