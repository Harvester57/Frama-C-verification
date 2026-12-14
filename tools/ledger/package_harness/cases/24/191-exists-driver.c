/* Issue 191 (package 24): in \exists integer i; lo <= i < hi && A && B, E-ACSL checks only B.
   Under test: i == 100 before i >= 0, false on this execution (size == 2: no i in [0, 2) is 100).
   Control (-DCONTROL): the same predicate with the two conjuncts swapped, false on the same
   execution. */
#include <stdio.h>

int main(void)
{
  int size = 2;
  int witnesses = 0;
  for (int i = 0; i < size; i++)
    if (i == 100 && i >= 0)
      witnesses++;
  printf("size = %d, witnesses: %d\n", size, witnesses);
  fflush(stdout);
#ifdef CONTROL
  /*@ assert control: \exists integer i; 0 <= i < size && i >= 0 && i == 100; */
#else
  /*@ assert under_test: \exists integer i; 0 <= i < size && i == 100 && i >= 0; */
#endif
  printf("end of main\n");
  return 0;
}
