/* GH #202 driver (package 80): the package's literals plus the issue's
   literal; each value is printed, and a branch taken only when the
   literal is not 1.0f records which way the run went. */
#include <stdio.h>

int main(void) {
  float f_up = 0x1.0000010000000001p0f;
  float f_neg = -0x1.0000010000000001p0f;
  float f_sub = 0x1.0000000000000001p-150f;
  float f_tie_even = 0x1.000001p0f;
  float f_tie_odd = 0x1.000003p0f;
  float f_issue = 0x1.0000010000000000000001p0f;
  int up_not_one = 0;
  int issue_not_one = 0;
  int sub_not_zero = 0;
  if (f_up != 1.0f) up_not_one = 1;
  if (f_issue != 1.0f) issue_not_one = 1;
  if (f_sub != 0.0f) sub_not_zero = 1;
  /*@ check c_up: f_up == 0x1.000002p0f; */
  /*@ check c_neg: f_neg == -0x1.000002p0f; */
  /*@ check c_sub: f_sub == 0x1p-149f; */
  /*@ check c_tie_even: f_tie_even == 0x1.000000p0f; */
  /*@ check c_tie_odd: f_tie_odd == 0x1.000004p0f; */
  /*@ check c_issue: f_issue == 0x1.000002p0f; */
  printf("f_up = %a\n", (double)f_up);
  printf("f_neg = %a\n", (double)f_neg);
  printf("f_sub = %a\n", (double)f_sub);
  printf("f_tie_even = %a\n", (double)f_tie_even);
  printf("f_tie_odd = %a\n", (double)f_tie_odd);
  printf("f_issue = %a\n", (double)f_issue);
  printf("up_not_one = %d issue_not_one = %d sub_not_zero = %d\n",
         up_not_one, issue_not_one, sub_not_zero);
  return 0;
}
