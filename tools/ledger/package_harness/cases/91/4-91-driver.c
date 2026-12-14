#include <math.h>
#include <stdio.h>

volatile int v = 1; /* run: infinity arms taken; Eva reads a volatile as any int */

int main(void) {
  setvbuf(stdout, NULL, _IONBF, 0);
  double d1 = v ? -INFINITY : 0.0;
#ifdef __FRAMAC__
  Frama_C_show_each_d1(d1);
#endif
  if ((float)d1 <= -1.0f) {
    /*@ check d1 != -INFINITY; */
    if (d1 == -INFINITY) {
#ifdef __FRAMAC__
      Frama_C_show_each_reached_d1(d1);
#endif
      printf("d1 branch reached: d1=%a (float)d1=%a\n", d1, (double)(float)d1);
    }
  }

  double d2 = v ? INFINITY : 0.0;
#ifdef __FRAMAC__
  Frama_C_show_each_d2(d2);
#endif
  if ((float)d2 >= 1.0f) {
    /*@ check d2 != INFINITY; */
    if (d2 == INFINITY) {
#ifdef __FRAMAC__
      Frama_C_show_each_reached_d2(d2);
#endif
      printf("d2 branch reached: d2=%a (float)d2=%a\n", d2, (double)(float)d2);
    }
  }

  return 0;
}
