/* Live reproducer for DEF-APRON-02 (#119):
   start_call omits coerce on call arguments, assigning out-of-range
   mathematical values to formal parameters. */
#include <stdio.h>

static unsigned int g_out = 0u;

static void callee(unsigned int p) {
  /*@ assert p == 0u || p == 4294967295u; */
  g_out = p;
}

int main(void) {
  unsigned int a = 4294967295u;
  callee(a + 1u);
  unsigned int r1 = g_out;
  unsigned int u = 1u;
  callee(-u);
  unsigned int r2 = g_out;
  /*@ assert r1 == 0u; */
  /*@ assert r2 == 4294967295u; */
  printf("r1=%u r2=%u\n", r1, r2);
  return 0;
}
