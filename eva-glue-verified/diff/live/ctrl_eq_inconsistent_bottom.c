// DEFECT: bug_eq_inconsistent_bottom
// ROLE: ctrl
// ISSUE: 198
// C99: defined on every path (the read happens while y and z are alive)
// ORACLE: ctrl_eq_scope_deref
// OBSERVED: no alarm and main terminates under either configuration
// RUN: cv | -eva -eva-no-show-progress -eva-domains cvalue
// RUN: eq | -eva -eva-no-show-progress -eva-domains cvalue,equality
// EXPECT: cv alarms=0
// EXPECT: eq alarms=0
// EXPECT: cv absent NON TERMINATING FUNCTION
// EXPECT: eq absent NON TERMINATING FUNCTION
/* control: q is read while both pointed locals are alive */
volatile int nd;
int *p, *q, r;
int main(void) {
  {
    int y = 1, z = 2;
    p = nd ? &y : &z;
    q = p;
    r = *q;
  }
  return r;
}
