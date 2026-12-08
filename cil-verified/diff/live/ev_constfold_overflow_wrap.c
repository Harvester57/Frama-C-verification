/* Evidence for bug_constfold_overflow_wrap: the six operations of the
   reproducer, executed one per process (argv[1] = 0..5) with volatile
   operands so that no compiler folds them; built with
   gcc -fsanitize=undefined, every one is reported as a runtime error. */
#include <limits.h>
#include <stdlib.h>
volatile int one = 1, m1 = -1, imax = INT_MAX, imin = INT_MIN;
int main(int argc, char **argv)
{
  int r = 0;
  switch (argc > 1 ? atoi(argv[1]) : -1) {
  case 0: r = imax + one; break;
  case 1: r = imin / m1; break;
  case 2: r = imin % m1; break;
  case 3: r = one << 31; break;
  case 4: r = -imin; break;
  case 5: r = m1 << 1; break;
  default: break;
  }
  return r == 77;
}
