// DEFECT: bug_eq_scope
// ROLE: bug
// ISSUE: 198
// C99: C99 6.2.4p2 (pointer value indeterminate after the pointee's lifetime ends) and J.2: using it is undefined
// ORACLE: eq_scope_deref
// OBSERVED: cvalue: 2 dangling alarms after the end of y's block; cvalue,equality: 0 alarms
// SOUND: a sound analysis keeps !\dangling at the read of the copy under cvalue,equality, as under cvalue alone
// RUN: cv | -eva -eva-no-show-progress -eva-domains cvalue
// RUN: eq | -eva -eva-no-show-progress -eva-domains cvalue,equality
// EXPECT: cv dangling=2
// EXPECT: cv present bug_eq_scope\.c:24:[^\[]*\\dangling\(&q\)
// EXPECT: cv present bug_eq_scope\.c:25:[^\[]*\\dangling\(&p\)
// EXPECT: eq alarms=0
/* #198 witness 2: dangling copy after block-scope exit */
volatile int nd;
int x;
int main(void) {
  int *p, *q;
  {
    int y = 1;
    p = nd ? &y : &x;
    q = p;
  }
  int *r = q;            /* UB when q == &y (lifetime of y ended) */
  return (r == p);
}
