#include <stdio.h>

int main(void) {
  char buf[16] = {0};
  fgets(buf, 16, stdin);
  /*@ taint buf[0 .. 15]; */
  char c1 = buf[1];
  /*@ check ctrl_target: !\tainted(c1); */
  return (int)c1;
}
