/* Control for INIT-06 (#67): direct assignment records clobbered local and marks ESCAPINGADDR. */
#include <stdint.h>

uintptr_t global_buf[2];
int main(void) {
  {
    int x = 42;
    global_buf[0] = (uintptr_t)&x;
  }
  /*@ assert !\dangling(&global_buf[0]); */
  return 0;
}
