#include <stdio.h>
int g_x;
void run(int a, int b, int n) {
  int i = 0, x = 0, k = (a == 0);
  while (i < n) {
    if (b) { x = 1; } else { if (k == 0) x = 2; else x = 3; }
    if (i == 0) break;
    i++;
  }
  g_x = x;
}
int main(void) {
  run(0, 0, 1);
  printf("g_x=%d\n", g_x);
  return 0;
}
