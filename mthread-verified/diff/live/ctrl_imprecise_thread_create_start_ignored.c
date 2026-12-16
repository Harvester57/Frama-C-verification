#include <mthread.h>
int g = 0;

void *w1(void *arg) {
  (void)arg;
  g = 42;
  return 0;
}

int main(void) {
  int t1 = Frama_C_thread_create("w1", w1, (void *)0);
  Frama_C_thread_start(t1);
  int r = g;
  /*@ assert r == 0; */
  return r;
}
