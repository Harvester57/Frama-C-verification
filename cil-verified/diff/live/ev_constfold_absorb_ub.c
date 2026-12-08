/* Evidence for bug_constfold_absorb_ub: the three absorbed operands,
   executed one per process (argv[1] = 0..2) with volatile operands; built
   with gcc -fsanitize=undefined, each one is reported as a runtime error. */
#include <stdlib.h>
volatile int y = 7, zr = 0;
int main(int argc, char **argv)
{
  int r = 0;
  switch (argc > 1 ? atoi(argv[1]) : -1) {
  case 0: r = 0 * (y / zr); break;
  case 1: r = 0 << (zr - 1); break;
  case 2: r = 0 & (y % zr); break;
  default: break;
  }
  return r == 77;
}
