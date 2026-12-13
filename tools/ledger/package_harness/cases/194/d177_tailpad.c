/* #177 (tail padding): f of the reproducer; WP proves ensures \result == 4. */
#include <stddef.h>
#include <stdio.h>

struct Inner { int a; char b; };
struct O1 { struct Inner in1; char c; };
struct O2 { int a; char b; char c; };

char f(void) {
  struct O1 o1;
  o1.in1.a = 1;
  o1.in1.b = 2;
  o1.c = 7;
  ((struct O2 *)&o1)->c = 4;
  return o1.c;
}

int main(void) {
  printf("sizeof(Inner)=%zu sizeof(O1)=%zu sizeof(O2)=%zu offsetof(O1,c)=%zu offsetof(O2,c)=%zu\n",
         sizeof(struct Inner), sizeof(struct O1), sizeof(struct O2),
         offsetof(struct O1, c), offsetof(struct O2, c));
  int r = f();
  printf("f returned %d; ensures \\result == 4 holds: %d\n", r, r == 4);
  return 0;
}
