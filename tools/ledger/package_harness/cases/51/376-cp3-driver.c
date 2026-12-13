/* GH #376 driver, CP-3 (the issue's reproducer with printf): under
   -warn-special-float none, -scf folds a to +inf and the printer writes
   the identifier inf.  The division 1.0 / 0.0 is defined only under
   Annex F (IEC 60559); in base ISO C it is undefined (C99 6.5.5p5). */
#include <stdio.h>

int main(void) {
  double a = 1.0 / 0.0;
  double b = a;
  printf("b = %a\n", b);
  return 0;
}
