/* #177, address variant: the two sides of addr_eq (v177.c) computed in C, with no access through the
   cast. The address of member c of a struct O2 at &o1g is (char *)&o1g + offsetof(struct O2, c). */
#include <stddef.h>
#include <stdio.h>

struct Inner { int a; char b; };
struct O1 { struct Inner in1; char c; };
struct O2 { int a; char b; char c; };
struct O1 o1g;

int main(void) {
  char *lhs = (char *)&o1g + offsetof(struct O2, c);
  char *rhs = (char *)&o1g.c;
  printf("offsetof(O2,c)=%zu offsetof(O1,c)=%zu addr_eq=%d\n",
         offsetof(struct O2, c), offsetof(struct O1, c), lhs == rhs);
  return 0;
}
