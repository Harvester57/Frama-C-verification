#include <stdio.h>
#include <string.h>

static int read_c1(const char *src) {
  char buf[16] = {0};
  strncpy(buf, src, 15);
  return (int)(unsigned char)buf[1];
}

int main(void) {
  printf("c1_a=%d c1_b=%d\n", read_c1("aA"), read_c1("aB"));
  return 0;
}
