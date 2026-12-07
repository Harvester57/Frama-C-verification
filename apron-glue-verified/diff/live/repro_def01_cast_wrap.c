/* Live reproducer for DEF-APRON-01 (#118):
   translate_expr on CastE omits coerce on operand type, losing unsigned
   wraparound and unsigned unary negation across widening casts. */
#include <stdio.h>

int main(void) {
  unsigned int a = 4294967295u;
  unsigned long long y = (unsigned long long)(a + 1u);
  unsigned int u = 1u;
  long long z = (long long)(-u);
  /*@ assert y == 0ULL; */
  /*@ assert z == 4294967295LL; */
  printf("y=%llu z=%lld\n", y, z);
  return 0;
}
