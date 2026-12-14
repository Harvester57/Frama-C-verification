/* GH #201 driver (package 187, case i2f, item q): the package's enum
   constant Q1 and its read q = Q1, with a printf of q.
   2^54 + 2^30 + 1 = 18014399583223809 rounds once to 0x1.000002p+54f
   (18014400656965632), so Q1 is 1 in gcc and clang.  Under -constfold,
   Cil.constFold rounds it to binary64, then to binary32 (0x1p+54), and
   the program Frama-C prints sets q = 0.  Q1 is not an integer constant
   expression in ISO C (C11 6.6p6: the cast converts to float); gcc and
   clang accept it as an extension (C11 6.6p10). */
#include <stdio.h>

enum { Q1 = (long long)(float)18014399583223809LL == 18014400656965632LL };

int main(void) {
  int q = Q1;
  printf("q = %d\n", q);
  return 0;
}
