/* Execution witness for issue 240: (_Bool)2 is 1 in C99, so assertion
   A: (_Bool)2 == 2 is false. Exits 1 when b != 2. */
#include <stdio.h>
volatile int two = 2;
int main(void)
{
  _Bool b = (_Bool)two;
  printf("b=%d\n", (int)b);
  if (b != 2) {
    printf("assert A: (_Bool)2 == 2 is false at runtime\n");
    return 1;
  }
  return 0;
}
