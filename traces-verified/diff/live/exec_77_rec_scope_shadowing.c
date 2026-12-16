#include <stdio.h>
int fact(int n) {
  if (n <= 1) return 1;
  return n * fact(n - 1);
}
int g_res;
int main(void) {
  g_res = fact(5);
  printf("g_res=%d\n", g_res);
  return 0;
}
