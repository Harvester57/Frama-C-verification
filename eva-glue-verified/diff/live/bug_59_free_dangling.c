// DEFECT: bug_59_free_dangling
// ROLE: bug
// ISSUE: 198
// C99: C99 6.2.4p2 (pointer value indeterminate after the pointee's lifetime ends) and J.2: using it is undefined
// ORACLE: free59_deref
// OBSERVED: cvalue: 2 dangling alarms (read of t[i], comparison r == p); cvalue,equality: 0 alarms
// SOUND: a sound analysis keeps !\dangling at the read of the copy under cvalue,equality, as under cvalue alone
// RUN: cv | -eva -eva-no-show-progress -eva-domains cvalue
// RUN: eq | -eva -eva-no-show-progress -eva-domains cvalue,equality
// EXPECT: cv dangling=2
// EXPECT: cv present bug_59_free_dangling\.c:38:[^\[]*\\dangling\(&t\[i\]\)
// EXPECT: cv present bug_59_free_dangling\.c:39:[^\[]*\\dangling\(&p\)
// EXPECT: eq alarms=0
/* Issue 59 (SymbolicLocs_core, bug_free_dangling).
   Concretely true: when nd == 0 the program is defined and prints ok=1;
   when nd != 0, p is freed and the read of t[i] at the line marked READ
   reads a dangling pointer (undefined behaviour). A sound analysis must
   therefore emit the alarm !\dangling(&t[i]) on that line, as the
   cvalue-only analysis does. This reproducer is deliberately not UB-free:
   the defect is a missing alarm, and only an execution with undefined
   behaviour can make that alarm a true one.
   Native Eva (-eva-domains symbolic-locations): no transfer function
   handles free, the key t[i] -> {&__malloc_main_l...} survives, answers the
   read with Alarmset.none, and the dangling alarm disappears. */
#include <stdio.h>
#include <stdlib.h>
volatile int nd;
int *t[2];
int i;
int main(void) {
  i = nd ? 0 : 1;
  int *p = malloc(sizeof(int));
  if (!p) return 0;
  *p = 3;
  t[0] = 0; t[1] = 0;
  t[i] = p;
  if (nd) free(p);
  int *r = t[i]; /* READ */
  int ok = (r == p);
  printf("ok=%d\n", ok);
  /*@ assert reach: \true; */
  return 0;
}
