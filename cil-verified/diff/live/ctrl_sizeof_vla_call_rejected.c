/* Control of bug_sizeof_vla_call_rejected: the size computed by a call
   before the sizeof, and a non-VLA sizeof whose operand is not evaluated. */
#include "show.h"
int calls;
int f(void) { calls++; return 3; }
int main(void)
{
  int n = f();
  unsigned long s = sizeof(int[n]);
  unsigned long t = sizeof(int[10]);
  SHOW(s, s);
  SHOW(t, t);
  SHOW(calls, calls);
  return 0;
}
