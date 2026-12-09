#include <stdlib.h>

int main(void) {
  unsigned short s[3] = {1, 2, 3};
  unsigned short *prev = seed48(s);
  /*@ assert ctl_seed_init: prev != \null; */
  return 0;
}
