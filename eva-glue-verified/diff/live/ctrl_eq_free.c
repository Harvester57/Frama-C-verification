// DEFECT: bug_eq_free
// ROLE: ctrl
// ISSUE: 198
// C99: defined on every path (reads before the free)
// ORACLE: ctrl_eq_free_deref
// OBSERVED: no alarm under either configuration
// RUN: cv | -eva -eva-no-show-progress -eva-domains cvalue
// RUN: eq | -eva -eva-no-show-progress -eva-domains cvalue,equality
// EXPECT: cv alarms=0
// EXPECT: eq alarms=0
/* control: same program, all reads happen before the free */
#include <stdlib.h>
volatile int nd;
int x;
int main(void) {
  int *p = nd ? malloc(sizeof(int)) : &x;
  if (!p) return 0;
  int *q = p;
  int *r = q;
  int ok = (r == p);
  if (p != &x) free(p);
  return ok;
}
