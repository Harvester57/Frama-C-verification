/* bug_bool_call_collapse (#244): b1 = g() with _Bool b1 and g returning
   unsigned char 2; C99 6.3.1.2 stores 1, the collapsed call stores 2. */
#include <stdio.h>
unsigned char g(void) { return 2; }
int main(void) {
  _Bool b1;
  b1 = g();
  /*@ assert b1 == 1; */
  printf("%d\n", (int)b1);
  return 0;
}
