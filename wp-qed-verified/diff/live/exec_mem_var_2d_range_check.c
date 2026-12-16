#include <stdio.h>
int a[3][4];
int main(void) {
  printf("total=%zu row=%zu\n", sizeof(a) / sizeof(int), sizeof(a[2]) / sizeof(int));
  return 0;
}
