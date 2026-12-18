#include <stdio.h>
volatile int v = 7;
int secret = 0;
int out = 0;

void rec(int n) {
  int loc = 0;
  if (n > 0) {
    loc = secret;
    rec(n - 1);
    out = loc;
  }
}

int main(void) {
  secret = v;
  rec(1);
  printf("out=%d\n", out);
  return 0;
}
