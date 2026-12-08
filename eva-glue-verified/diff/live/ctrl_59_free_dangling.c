// DEFECT: bug_59_free_dangling
// ROLE: ctrl
// ISSUE: 198
// C99: defined on every path (read before the free)
// ORACLE: ctrl_free59_deref
// OBSERVED: no alarm under either configuration
// RUN: cv | -eva -eva-no-show-progress -eva-domains cvalue
// RUN: eq | -eva -eva-no-show-progress -eva-domains cvalue,equality
// EXPECT: cv alarms=0
// EXPECT: eq alarms=0
/* control for 59_free_dangling: the read of t[i] happens before the free */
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
  int *r = t[i]; /* READ */
  int ok = (r == p);
  if (nd) free(p);
  printf("ok=%d\n", ok);
  /*@ assert reach: \true; */
  return 0;
}
