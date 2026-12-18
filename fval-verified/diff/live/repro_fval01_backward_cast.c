/* FVAL-01 / GitHub issue #4 (Soundness):
 * Float_interval.backward_cast Double->Single drops +-infinity under -warn-special-float none.
 */
#include <math.h>

volatile int v = 1;
int reached_neg = 0;
int reached_pos = 0;

int main(void) {
  double d1 = v ? -INFINITY : 0.0;
  if ((float)d1 <= -1.0f) {
    /*@ check d1 != -INFINITY; */
    if (d1 == -INFINITY) {
      reached_neg = 1;
    }
  }

  double d2 = v ? INFINITY : 0.0;
  if ((float)d2 >= 1.0f) {
    /*@ check d2 != INFINITY; */
    if (d2 == INFINITY) {
      reached_pos = 1;
    }
  }
  return reached_neg + reached_pos;
}
