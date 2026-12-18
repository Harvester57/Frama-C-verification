#include "__fc_builtin.h"
int main(void) {
  int i = Frama_C_interval(1, 10);
  int j = Frama_C_interval(1, 10);
  int *p = (int *)0 + i;
  int *q = (int *)0 + j;
  int reached = 0;
  if (p - q == 1) {
    if (i == 5) {
      reached = 1;
    }
  }
  /*@ check reached == 0; */
  return reached;
}
