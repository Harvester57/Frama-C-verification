#include <stdio.h>

union U {
  char c;
  int i;
};

int main(void) {
  union U u;
  u.i = 0x01020300;
  if (u.c == 0) {
    int x = u.i;
    puts("after reached");
    printf("x %d\n", x);
  }
  puts("end reached");
  return 0;
}
