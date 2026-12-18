/* Pure-CLI reproducer for GH #215 (bug_false_reachable_dead,
 * src/kernel/services/ast_data/property_status.ml:1002-1025).
 *
 * Eva evaluates requires pU: P(g) to Unknown, reaches assert pP: g > 2
 * with g == 1, and emits Invalid (False_if_reachable under Unknown
 * reachability). WP proves pP under requires pU + axiom ax and emits
 * True with valid hypotheses. Property_status.merge_hypotheses_and_local_status
 * sees (Valid set, Local.Inconsistent) with valid_map = {Wp} and
 * invalid_map = {} and fabricates Valid_but_dead ("[ Dead ]", "Locally
 * valid, but unreachable.") even though no hypothesis is invalid and
 * main() executes pP with g == 1 (pP=0).
 */
#ifndef __FRAMAC__
#include <stdio.h>
#endif

/*@ axiomatic A {
      predicate P(integer x);
      axiom ax: \forall integer x; P(x) ==> x > 2;
    } */
int g = 1;

/*@ requires pU: P(g); */
int main(void) {
  /*@ assert pP: g > 2; */
#ifndef __FRAMAC__
  printf("pP=%d\n", g > 2);
#endif
  return 0;
}
