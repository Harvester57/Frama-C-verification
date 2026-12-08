// DEFECT: bug_eq_scope
// ROLE: ctrl
// ISSUE: 198
// C99: defined on every path (reads inside y's block)
// ORACLE: ctrl_eq_scope_deref
// OBSERVED: no alarm under either configuration
// RUN: cv | -eva -eva-no-show-progress -eva-domains cvalue
// RUN: eq | -eva -eva-no-show-progress -eva-domains cvalue,equality
// EXPECT: cv alarms=0
// EXPECT: eq alarms=0
/* control: reads happen while y is still alive */
volatile int nd;
int x;
int main(void) {
  int *p, *q;
  int ok;
  {
    int y = 1;
    p = nd ? &y : &x;
    q = p;
    int *r = q;
    ok = (r == p);
  }
  return ok;
}
