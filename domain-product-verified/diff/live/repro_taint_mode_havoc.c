#include <stdio.h>
volatile int nd;
int secret, pub, out;
void copy(void) { pub = secret; }
int main(void) {
  secret = nd ? 7 : 8;
  /*@ taint secret; */
  copy();
  out = pub;
  printf("out=%d\n", out);
  /*@ check not_tainted: !\tainted(out); */
  return 0;
}
