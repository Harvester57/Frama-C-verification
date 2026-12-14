#include <stdio.h>

volatile int nondet;

int main(void) {
  setvbuf(stdout, NULL, _IONBF, 0);
  double x = nondet ? 0.0 : (0.0 / 0.0);
#ifdef __FRAMAC__
  Frama_C_show_each_x(x);
#endif
  if ((!(x < 1.0)) == 1) {
    /*@ assert \false; */
#ifdef __FRAMAC__
    Frama_C_show_each_reached(x);
#endif
    printf("then-branch reached: x=%a (x < 1.0)=%d\n", x, x < 1.0);
    return 0;
  }
  printf("else-branch: x=%a\n", x);
  return 0;
}
