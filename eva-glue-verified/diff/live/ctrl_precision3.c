// DEFECT: bug_precision3
// ROLE: ctrl
// ISSUE: 198
// C99: defined on every path (r consumed before the free)
// ORACLE: ctrl_precision3_deref
// OBSERVED: no alarm under any configuration
// RUN: cv | -eva -eva-no-show-progress -eva-domains cvalue
// RUN: p2 | -eva -eva-no-show-progress -eva-precision 2
// RUN: p3 | -eva -eva-no-show-progress -eva-precision 3
// EXPECT: cv alarms=0
// EXPECT: p2 alarms=0
// EXPECT: p3 alarms=0
/* control: same shape, r is consumed before the free */
#include <stdlib.h>
volatile int nd;
int x;
int main(void) {
  int c = 0;
  int *p = nd ? malloc(sizeof(int)) : &x;
  if (!p) return 0;
  int *q = p;
  if (nd) c++; if (nd) c++; if (nd) c++; if (nd) c++; if (nd) c++;
  if (nd) c++; if (nd) c++; if (nd) c++; if (nd) c++;
  int *r = q;
  int ok = (r != 0);
  if (p != &x) free(p);
  return c + ok;
}
