#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define SHOW(tag, v) Frama_C_show_each_##tag(v)
#else
#define SHOW(tag, v) printf(#tag " %d\n", (int)(v))
#endif
/* Control for bug_asm_written_formal.c: same callee, but the formal is overwritten by a C assignment. */
void set5(int a) {
  a = 5;
  if (a != 5) for (;;);
  SHOW(a_in_callee, a);
}
int main(void) {
#ifdef __FRAMAC__
  int y = Frama_C_interval(0, 9);
#else
  for (int y = 0; y <= 9; y++)
#endif
  {
    set5(y);
    SHOW(y_after_call, y);
  }
  return 0;
}
