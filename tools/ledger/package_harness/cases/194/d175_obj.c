/* #175: requires \valid(p); ensures \object_pointer(p + (0..1000)).
   p = &x for a single int x (an array of one element, C11 6.5.6p7): only p
   and p + 1 (one past) are object pointers; p + 2 .. p + 1000 are not.
   Offsets are computed as integers, no out-of-bounds pointer is formed. */
#include <stdio.h>

void f(int *p) {
  *p = 1;
}

int main(void) {
  int x = 0;
  f(&x);
  size_t n = sizeof x / sizeof(int);
  printf("x=%d object length=%zu element(s); p+k is an object pointer iff 0 <= k <= %zu; k=1000 ok=%d\n",
         x, n, n, 1000 <= (int)n);
  return 0;
}
