#include <stdint.h>
#include <stdio.h>

int main(void) {
  setvbuf(stdout, NULL, _IONBF, 0);
  unsigned long addr = 0x1001UL;
  int *ip;
  ip = (int *)addr;
  printf("(uintptr_t)ip = %#lx, %% _Alignof(int) = %u\n", (unsigned long)(uintptr_t)ip, (unsigned)((uintptr_t)ip % _Alignof(int)));
#ifdef DEREF
  int r = *ip;
  printf("*ip = %d\n", r);
#endif
  return 0;
}
