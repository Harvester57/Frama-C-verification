#include <mthread.h>
int global_x = 0;

void *worker(void *arg) {
  int *p = (int *)arg;
  *p = 42;
  return 0;
}

int main(void) {
  int t = Frama_C_thread_create("w", worker, &global_x);
  Frama_C_thread_start(t);
  int r = global_x;
  /*@ assert r == 0; */
  return r;
}
