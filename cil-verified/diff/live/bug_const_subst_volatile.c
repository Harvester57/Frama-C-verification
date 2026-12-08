/* bug_const_subst_volatile: under -constfold, Substitute_const_globals
   registers every const arithmetic global, including const volatile ones,
   and replaces their reads by the initializer.  A volatile object may be
   modified by means unknown to the implementation (C99 6.7.3p6): gcc and
   clang emit a load of hw at -O2, and `frama-c -eva` gives the read the
   value [--..--]; `frama-c -constfold -eva` gives {5} and the program
   printed by `-print` has no read of hw left. */
#include "show.h"
const volatile int hw = 5;
int read_hw(void) { return hw; }
int main(void)
{
  SHOW(h, read_hw());
  return 0;
}
