/* Live reproducer for DEF-APRON-04 (#121):
   reduce_apron_itv injects Ival.bottom into Main_values.Interval.t when
   Cvalue congruence {0, 2} and Apron interval [1, 1] have empty intersection,
   raising uncaught Abstract_interp.Error_Bottom in ival_to_interval. */
#include <stdio.h>

int main(void) {
  int x = 0;
  int r = 0;
  for (int i = 0; i < 2; i++) {
    x = i * 2;
    if (x == 1) {
      r = x + 1;
    }
  }
  /*@ assert r == 0; */
  printf("r=%d\n", r);
  return 0;
}
