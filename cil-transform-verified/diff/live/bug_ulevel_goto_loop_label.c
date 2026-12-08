/* bug_ulevel_goto_loop_label (#252): -ulevel copies a goto to the
   labelled loop itself with a dangling target, printed as
   goto __invalid_label; Frama-C reports an internal error (exit 4) and
   the printed code does not compile. */
#include <stdio.h>
int main(void) {
  int i = 0, n = 0;
L:
  while (i < 5) {
    i++;
    n++;
    if (n == 2) {
      i = 0;
      goto L;
    }
  }
  printf("%d %d\n", i, n);
  return 0;
}
