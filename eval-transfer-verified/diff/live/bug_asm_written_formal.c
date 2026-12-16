#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define SHOW(tag, v) Frama_C_show_each_##tag(v)
#else
#define SHOW(tag, v) printf(#tag " %d\n", (int)(v))
#endif

/* The asm statement overwrites the formal 'a' (a local copy):
   the caller's argument is never modified. */
void set5(int a) {
  __asm__ volatile ("movl $5, %0" : "=r"(a));
  if (a != 5) for (;;);   /* never taken concretely: a is always 5 here */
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
