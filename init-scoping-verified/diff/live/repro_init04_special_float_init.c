/* INIT-04 / GitHub issue #65 (Soundness):
 * cvalue_init.ml:108-112 (initialize_var_using_type hardcodes Fval.top_finite).
 */
#include <math.h>

double g;
int main(double x) {
  int a = isnan(x);
  int b = isinf(x);
  int c = isnan(g);
  /*@ assert a == 0; */
  /*@ assert b == 0; */
  /*@ assert c == 0; */
  return a + b + c;
}
