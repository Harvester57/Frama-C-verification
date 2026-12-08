// DEFECT: bug_f2i_real_arith_pred
// ROLE: bug
// FRAMAC: -wp -wp-prover qed -wp-no-rte
// UB: yes
// EXPECT: present float_to_int: d \+ 512\.0 < 9223372036854775808
// EXPECT_WP: proved typed_g_assert_rte_float_to_int
// OBSERVED: same defect on double -> long long (2^63 - 1024 + 512 rounds to 2^63)
#include <stdio.h>
/*@ requires d == 9223372036854774784.0; */
long long g(double d) { return (long long)(d + 512.0); }
int main(void) {
  printf("%lld\n", g(9223372036854774784.0));
  return 0;
}
