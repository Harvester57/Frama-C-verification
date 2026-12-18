#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define DUMP() Frama_C_dump_each()
#else
#define DUMP() ((void)0)
#endif
int g, h, sink;
void f(int a) { sink = a; }
int main(void) {
  void (*fp)(int) = f;
  f(g);
  fp(h);
  DUMP();
  printf("sink=%d\n", sink);
  return 0;
}
