/* ctl_bool_call_collapse (#244 control): the same source analysed with
   -no-collapse-call-cast, which keeps the conversion of the call result. */
#include <stdio.h>
unsigned char g(void) { return 2; }
int main(void) {
  _Bool b1;
  b1 = g();
  /*@ assert b1 == 1; */
  printf("%d\n", (int)b1);
  return 0;
}
