// DEFECT: bug_f2i_real_arith_pred
// ROLE: bug
// FRAMAC: -wp -wp-prover qed -wp-no-rte
// UB: yes
// EXPECT: present float_to_int: a \+ 64\.0f < 2147483648
// EXPECT_WP: proved typed_f_assert_rte_float_to_int
// OBSERVED: the float_to_int alarm reads a + 64.0f as an exact real sum; WP proves it although (int)(a + 64.0f) overflows
#include <stdio.h>
/*@ requires a == 2147483520.0f; */
int f(float a) { return (int)(a + 64.0f); }
int main(void) {
  printf("%d\n", f(2147483520.0f));
  return 0;
}
