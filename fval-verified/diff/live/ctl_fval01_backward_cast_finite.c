/* Control for FVAL-01 (#4): finite double values survive backward_cast Double->Single. */
#include <math.h>

volatile int v = 1;
int reached_neg = 0;
int reached_pos = 0;

int main(void) {
  double d1 = v ? -1e38 : 0.0;
  if ((float)d1 <= -1.0f) {
    /*@ check d1 != -1e38; */
    if (d1 == -1e38) {
      reached_neg = 1;
    }
  }

  double d2 = v ? 1e38 : 0.0;
  if ((float)d2 >= 1.0f) {
    /*@ check d2 != 1e38; */
    if (d2 == 1e38) {
      reached_pos = 1;
    }
  }
  return reached_neg + reached_pos;
}
