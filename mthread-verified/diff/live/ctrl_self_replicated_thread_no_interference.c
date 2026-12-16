#include <mthread.h>
int g = 0;

void *worker1(void *arg) {
  (void)arg;
  g = 42;
  return 0;
}

void *worker2(void *arg) {
  (void)arg;
  int r = g;
  /*@ assert r == 0; */
  return 0;
}

int main(void) {
  int t1 = Frama_C_thread_create("w1", worker1, (void *)0);
  int t2 = Frama_C_thread_create("w2", worker2, (void *)0);
  Frama_C_thread_start(t1);
  Frama_C_thread_start(t2);
  return 0;
}
