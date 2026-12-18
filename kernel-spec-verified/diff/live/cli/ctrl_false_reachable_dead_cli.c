/* Paired CLI control for GH #215 (bug_false_reachable_dead).
 *
 * With a satisfied precondition pU: g > 0 and no conflicting WP proof
 * for pP: g > 2, Eva reports pP as [ Alarm ] rather than fabricating
 * [ Dead ].
 */
#ifndef __FRAMAC__
#include <stdio.h>
#endif

int g = 1;

/*@ requires pU: g > 0; */
int main(void) {
  /*@ assert pP: g > 2; */
#ifndef __FRAMAC__
  printf("pP=%d\n", g > 2);
#endif
  return 0;
}
