/* GH #205 driver (package 189, case desig): the package's file with a
   printf of the values.  C11 6.7.9p19: the brace list .b = { 7 }
   initializes all of b and overrides .b[1] = 5; gcc and clang print
   g1b0 = 7 g1b1 = 0 g2py = 0 g3_01 = 0 l1b1 = 0.  cabs2cil applies the
   brace list on top of the earlier designators: the program Frama-C prints
   keeps 5, 4, 6 and 5. */
#include <stdio.h>

struct I { int a; int b[3]; };
struct P { int x; int y; };
struct Q { struct P p; int z; };

struct I g1 = { .b[1] = 5, .b = { 7 } };
struct Q g2 = { .p.y = 4, .p = { 1 } };
int g3[2][2] = { [0][1] = 6, [0] = { 2 } };

int main(void) {
  struct I l1 = { .b[1] = 5, .b = { 7 } };
  printf("g1b0 = %d g1b1 = %d g2py = %d g3_01 = %d l1b1 = %d\n",
         g1.b[0], g1.b[1], g2.p.y, g3[0][1], l1.b[1]);
  return 0;
}
