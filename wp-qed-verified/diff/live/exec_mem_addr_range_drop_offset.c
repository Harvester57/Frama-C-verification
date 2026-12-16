#include <stdio.h>
int main(void) {
  int a[10] = {0};
  int sep = (&a[2] < &a[5]);
  printf("sep=%d\n", sep);
  return 0;
}
