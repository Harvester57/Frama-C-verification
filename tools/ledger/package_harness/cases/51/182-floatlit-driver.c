/* Issue 182 (package 51): E-ACSL emits the float literal of an annotation with 12 significant
   digits. Under test: f != 0.1f, false on this execution (f == 0.1f). Control (-DCONTROL):
   f == 0.5f, false on the same execution, with a literal that 12 digits print exactly. */
#include <stdio.h>

int main(void)
{
  float f = 0.1f;
  printf("f == 0.1f: %d, f = %a\n", f == 0.1f, (double)f);
  fflush(stdout);
#ifdef CONTROL
  /*@ assert control: f == 0.5f; */
#else
  /*@ assert under_test: f != 0.1f; */
#endif
  printf("end of main\n");
  return 0;
}
