// DEFECT: bug_shift_lhs_message_direction
// ROLE: bug
// ISSUE: 217
// C99: a >> 1 with a < 0 is implementation-defined (6.5.7p5); -warn-right-shift-negative makes Eva warn
// OBSERVED: the alarm on the right shift a >> 1 is titled 'invalid LHS operand for left shift'
// SOUND: the message names the right shift
// RUN: rsn | -eva -eva-no-show-progress -warn-right-shift-negative
// EXPECT: rsn present bug_shift_lhs_message_direction\.c:13: Warning: invalid LHS operand for left shift\. assert 0 . a;
// EXPECT: rsn alarms=1
volatile int nd;
int main(void) {
  int a = nd;
  int rs = a >> 1;
  return rs;
}
