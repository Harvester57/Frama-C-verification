/* GH #210 driver (package 187, case logic): the package's three
   expressions with a printf.  && and || yield 0 or 1 (C11 6.5.13p3,
   6.5.14p3): gcc and clang print a = 1 b = 1 c = 1.  Under
   -keep-logical-operators -constfold, Cil.constFoldBinOp folds 5 && 7 to
   7 and 0 || 80 to 80: the program Frama-C prints sets a = 3, b = 80,
   c = 0. */
#include <stdio.h>

int y = 9;

int main(void) {
  int a = ((y * 0 + 5) && 7) & 3;
  int b = (y * 0 || 80) * 1;
  int c = ((y & 0) + 2 && 4) == 1;
  printf("a = %d b = %d c = %d\n", a, b, c);
  return 0;
}
