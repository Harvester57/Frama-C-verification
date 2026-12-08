// DEFECT: bug_eq_inconsistent_bottom
// ROLE: bug
// ISSUE: 198
// C99: C99 6.2.4p2 and J.2: both pointed locals are dead at the read, so every execution reads an indeterminate pointer value
// ORACLE: eq_scope_deref
// OBSERVED: cvalue: red !\dangling(&q) at the read and the rest of main is dead; cvalue,equality: 0 alarms and the rest of main is dead (silent Bottom: Alarmset.inter of cvalue's False status with equality's none is Inconsistent, domain_product.ml:60)
// SOUND: a sound analysis reports the (invalid) !\dangling alarm before cutting the path, as cvalue alone does
// RUN: cv | -eva -eva-no-show-progress -eva-domains cvalue
// RUN: eq | -eva -eva-no-show-progress -eva-domains cvalue,equality
// EXPECT: cv dangling=1
// EXPECT: cv present bug_eq_inconsistent_bottom\.c:24:[^\[]*\\dangling\(&q\)
// EXPECT: cv present NON TERMINATING FUNCTION
// EXPECT: eq alarms=0
// EXPECT: eq present NON TERMINATING FUNCTION
/* #198, silent Bottom variant (adapter audit candidate N1) */
volatile int nd;
int *p, *q, r;
int main(void) {
  {
    int y = 1, z = 2;
    p = nd ? &y : &z;
    q = p;
  }
  r = *q; /* READ: q dangling on every path */
  return r;
}
