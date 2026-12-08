// DEFECT: bug_precision3
// ROLE: bug
// ISSUE: 198
// C99: C99 6.2.4p2 (pointer value indeterminate after the pointee's lifetime ends) and J.2: using it is undefined
// ORACLE: precision3_deref
// OBSERVED: cvalue: 1 dangling alarm on return; the stock meta-option -eva-precision 2 or 3 (which enables the equality domain) gives 0; precision 3 with -eva-domains cvalue keeps it
// SOUND: -eva-precision n never loses an alarm that cvalue alone reports
// RUN: cv | -eva -eva-no-show-progress -eva-domains cvalue
// RUN: p2 | -eva -eva-no-show-progress -eva-precision 2
// RUN: p3 | -eva -eva-no-show-progress -eva-precision 3
// RUN: p3_cv | -eva -eva-no-show-progress -eva-precision 3 -eva-domains cvalue
// EXPECT: cv dangling=1
// EXPECT: cv present bug_precision3\.c:34:[^\[]*\\dangling\(&r\)
// EXPECT: p2 alarms=0
// EXPECT: p3 alarms=0
// EXPECT: p3 present option -eva-domains set to 'cvalue,equality,gauges,symbolic-locations'
// EXPECT: p3_cv dangling=1
/* #198 exposure through the stock meta-option -eva-precision 3 (which enables
   the equality domain). The 9 independent branches exhaust the slevel (35 at
   precision 3) so states are merged; exact merge point not analysed.
   UB: when p was malloc'ed, r (== q == p) is read after free(p). */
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
  if (p != &x) free(p);
  return c + (r != 0);   /* UB when p was malloc'ed: r indeterminate */
}
