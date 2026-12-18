/* Control for BMEM-08 (#56): calloc(SIZE_MAX / 2 + 2, 2) exceeds max_byte_size = SIZE_MAX + 1. */
#include <stdlib.h>
#include <stdint.h>

void *p;
int is_null = -1;

int main(void) {
  p = calloc(SIZE_MAX / 2 + 2, 2);
  is_null = (p == 0);
  return is_null;
}
