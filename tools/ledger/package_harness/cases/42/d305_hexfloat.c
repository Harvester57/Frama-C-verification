/* #305 / package 42, CASE_real: three() returns 0x1.8p1f, i.e. 3.
   WP under -wp-model +real proves ensures \result == 0.0. */
#include <stdio.h>

float three(void) { return 0x1.8p1f; }

int main(void) {
  float r = three();
  printf("three()=%a (%g); \\result == 0.0 holds: %d\n", (double)r, (double)r, r == 0.0);
  return 0;
}
