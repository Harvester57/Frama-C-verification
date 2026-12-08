// DEFECT: bug_f2i_real_arith_pred
// ROLE: ctrl
// FRAMAC: -wp -wp-prover qed -wp-no-rte
// UB: yes
// EXPECT: present float_to_int: t < 2147483648
// EXPECT_WP: unproved typed_f_assert_rte_float_to_int
// OBSERVED: with the rounded sum stored in t first, the alarm talks about the float value and is not proved
#include <stdio.h>
/*@ requires a == 2147483520.0f; */
int f(float a) { float t = a + 64.0f; return (int)t; }
int main(void) {
  printf("%d\n", f(2147483520.0f));
  return 0;
}
