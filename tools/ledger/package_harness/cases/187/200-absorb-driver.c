/* GH #200 driver (package 187, case absorb).
   The source text of each f_* is the package's.  y comes from a volatile
   read (7 natively, any int for Frama-C).  One operation runs per process,
   selected with -DCASE_<op>; Frama-C gets the same macro through
   -cpp-extra-args. */
#include <stdio.h>

volatile int nd = 7;

int f_mul(int y) { return 0 * (y / 0); }
int f_shl(int y) { return 0 << (y - 1); }
int f_and(int y) { return 0 & (y % 0); }
int f_land(int y) { return (y / 0) && 0; }
int f_lor(int y) { return (y / 0) || 1; }

int main(void) {
  int r = 0;
  int y = nd;
  printf("prefix: y = %d\n", y);
  fflush(stdout);
#if defined(CASE_mul)
  r = f_mul(y);
#elif defined(CASE_shl)
  r = f_shl(0);
#elif defined(CASE_and)
  r = f_and(y);
#elif defined(CASE_land)
  r = f_land(y);
#elif defined(CASE_lor)
  r = f_lor(y);
#endif
  printf("r = %d\n", r);
  return 0;
}
