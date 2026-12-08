// DEFECT: bug_eq_free
// ROLE: bug
// ISSUE: 198
// C99: C99 6.2.4p2 (pointer value indeterminate after the pointee's lifetime ends) and J.2: using it is undefined
// ORACLE: eq_free_deref
// OBSERVED: cvalue: 2 dangling alarms (copy r = q, comparison r == p); cvalue,equality: 0 alarms (equality coop_eval answers Alarmset.none, the product's inter erases them)
// SOUND: a sound analysis keeps !\dangling at the read of the copy under cvalue,equality, as under cvalue alone
// RUN: cv | -eva -eva-no-show-progress -eva-domains cvalue
// RUN: eq | -eva -eva-no-show-progress -eva-domains cvalue,equality
// EXPECT: cv dangling=2
// EXPECT: cv present bug_eq_free\.c:23:[^\[]*\\dangling\(&q\)
// EXPECT: cv present bug_eq_free\.c:24:[^\[]*\\dangling\(&p\)
// EXPECT: eq alarms=0
/* #198 witness 1: dangling copy after free on a joined (valid|dangling) state */
#include <stdlib.h>
volatile int nd;
int x;
int main(void) {
  int *p = nd ? malloc(sizeof(int)) : &x;
  if (!p) return 0;
  int *q = p;
  if (p != &x) free(p);
  int *r = q;            /* UB when p was malloc'ed: q indeterminate */
  int ok = (r == p);
  return ok;
}
