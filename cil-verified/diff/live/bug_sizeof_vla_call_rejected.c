/* bug_sizeof_vla_call_rejected: the operand of sizeof is evaluated when
   its type is a variable length array type (C99 6.5.3.4p2), so
   sizeof(int[f()]) calls f once.  gcc and clang: s = 12, calls = 1;
   Frama-C aborts with "Call to f in constant." (cabs2cil.ml:7071). */
#include "show.h"
int calls;
int f(void) { calls++; return 3; }
int main(void)
{
  unsigned long s = sizeof(int[f()]);
  SHOW(s, s);
  SHOW(calls, calls);
  return 0;
}
