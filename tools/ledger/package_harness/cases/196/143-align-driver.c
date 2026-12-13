#include <stdint.h>
#include <stdio.h>

int main(void) {
  setvbuf(stdout, NULL, _IONBF, 0);
  char buf[8] = {0};
  char *cp = &buf[1];
  int *ip;
  ip = (int *)cp;
  printf("(uintptr_t)ip %% _Alignof(int) = %u\n", (unsigned)((uintptr_t)ip % _Alignof(int)));
  int r = *ip;
  printf("*ip = %d\n", r);
  return 0;
}
