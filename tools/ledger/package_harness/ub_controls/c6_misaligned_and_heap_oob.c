#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void) {
  char *buf = malloc(8);
  if (!buf) return 1;
  memset(buf, 0, 8);
  int *q = (int *)(buf + 1);
  printf("%d\n", *q);
  printf("%d\n", buf[8]);
  free(buf);
  return 0;
}
