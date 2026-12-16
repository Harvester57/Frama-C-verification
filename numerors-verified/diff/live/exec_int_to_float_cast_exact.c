#include <stdio.h>
int main(void) {
  int i = 16777217;
  float f = (float)i;
  printf("f=%.0f diff=%.0f\n", (double)f, (double)f - (double)i);
  return 0;
}
