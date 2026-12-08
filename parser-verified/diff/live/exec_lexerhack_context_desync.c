#include <stdio.h>
typedef int T;
static int test_block(void) {
  int T = 2;
  {
    typedef int T;
    T a = 1;
    (void)a;
  }
  {
    int x = 10;
    return (T) - x;
  }
}
static int test_for(void) {
  for (int T = 0; T < 1; T++) {}
  T x = 42;
  return x;
}
int main(void) {
  int b = test_block();
  int f = test_for();
  printf("block=%d for=%d\n", b, f);
  return (b == -8 && f == 42) ? 1 : 0;
}
