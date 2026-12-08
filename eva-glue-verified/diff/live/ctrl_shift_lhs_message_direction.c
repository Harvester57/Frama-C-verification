// DEFECT: bug_shift_lhs_message_direction
// ROLE: ctrl
// ISSUE: 217
// C99: a << 1 with a < 0 is undefined (6.5.7p4)
// OBSERVED: the same message on a left shift is correct
// RUN: lsn | -eva -eva-no-show-progress
// EXPECT: lsn present ctrl_shift_lhs_message_direction\.c:11: Warning: invalid LHS operand for left shift\. assert 0 . a;
volatile int nd;
int main(void) {
  int a = nd;
  int ls = a << 1;
  return ls;
}
