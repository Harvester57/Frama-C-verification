#ifdef __FRAMAC__
#include "__fc_builtin.h"
#else
#include <stdio.h>
#endif
struct S { unsigned u3 : 3; } s;
void f(int x) {
  s.u3 = x;
  if (s.u3 == 1) {
#ifdef __FRAMAC__
    Frama_C_show_each_x(x);
#else
    printf("x %d\n", x);
#endif
  }
}
int main(void) {
#ifdef __FRAMAC__
  f(Frama_C_interval(0, 15));
#else
  for (int x = 0; x <= 15; x++) f(x);
#endif
  return 0;
}
