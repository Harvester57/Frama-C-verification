/* bug_desig_brace_reinit_stale: cabs2cil applies a brace initializer for a
   subobject on top of the earlier designated initializers of that
   subobject instead of overriding them (C11 6.7.9p19, as implemented by
   gcc and clang, which also warn -Woverride-init / -Winitializer-overrides).
   gcc and clang: g1.b[1] = 0, g2.p.y = 0, g3[0][1] = 0, l1.b[1] = 0;
   Frama-C (default path, -print and -eva): 5, 4, 6, 5. */
#include "show.h"
struct I { int a; int b[3]; };
struct P { int x; int y; };
struct Q { struct P p; int z; };
struct I g1 = { .b[1] = 5, .b = { 7 } };
struct Q g2 = { .p.y = 4, .p = { 1 } };
int g3[2][2] = { [0][1] = 6, [0] = { 2 } };
int main(void)
{
  struct I l1 = { .b[1] = 5, .b = { 7 } };
  SHOW(g1b1, g1.b[1]);
  SHOW(g2py, g2.p.y);
  SHOW(g3, g3[0][1]);
  SHOW(l1b1, l1.b[1]);
  SHOW(g1b0, g1.b[0]);
  return 0;
}
