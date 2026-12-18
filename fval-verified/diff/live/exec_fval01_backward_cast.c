/* Concrete C99 witness for FVAL-01 (#4): both +-INFINITY branches execute in IEEE-754 C99. */
#include <math.h>
#include <stdio.h>

volatile int v = 1;

int main(void) {
  int reached_neg = 0;
  int reached_pos = 0;

  double d1 = v ? -INFINITY : 0.0;
  if ((float)d1 <= -1.0f) {
    if (d1 == -INFINITY) {
      reached_neg = 1;
    }
  }

  double d2 = v ? INFINITY : 0.0;
  if ((float)d2 >= 1.0f) {
    if (d2 == INFINITY) {
      reached_pos = 1;
    }
  }

  printf("reached_neg=%d reached_pos=%d\n", reached_neg, reached_pos);
  return 0;
}
