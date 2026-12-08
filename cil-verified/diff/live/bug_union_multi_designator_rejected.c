/* bug_union_multi_designator_rejected: a union initializer with two
   designators (the last one wins, C99 6.7.9p17-19) is valid C99, accepted
   by gcc and clang with -std=c99 -pedantic (u = 16909060, g.c = 9);
   Frama-C aborts with "Can initialize only one field for union"
   (cabs2cil.ml:3105). */
#include "show.h"
union U { int i; char c; };
union U g = { .i = 0x01020304, .c = 9 };
int main(void)
{
  union U u = { .c = 1, .i = 0x01020304 };
  SHOW(u, u.i);
  SHOW(gc, g.c);
  return 0;
}
