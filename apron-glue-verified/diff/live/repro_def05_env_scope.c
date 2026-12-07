/* Live reproducer for DEF-APRON-05 (#122):
   Environment mismatches in is_included/widen/narrow/compare, duplicate
   variable in enter_scope, non-antisymmetric compare, and half-bounded reduce. */
#include <stdio.h>

int main(void) {
  int sum = 0;
  for (int i = 0; i < 3; i++) {
    int local_v = i + 1;
    sum = sum + local_v;
  }
  /*@ assert sum == 6; */
  printf("sum=%d\n", sum);
  return 0;
}
