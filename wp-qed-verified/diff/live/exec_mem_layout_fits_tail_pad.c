#include <stddef.h>
#include <stdio.h>
struct Inner { int a; char b; };
struct O1 { struct Inner in1; char c; };
struct O2 { int a; char b; char c; };
int main(void) {
  size_t off1 = offsetof(struct O1, c);
  size_t off2 = offsetof(struct O2, c);
  printf("off1=%zu off2=%zu diff=%d\n", off1, off2, off1 != off2);
  return 0;
}
