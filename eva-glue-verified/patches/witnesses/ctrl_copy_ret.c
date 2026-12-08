#include <stdlib.h>
volatile int nd;
int x;
int *g(void) {
  int *p = nd ? malloc(sizeof(int)) : &x;
  if (!p) return &x;
  int *q = p;
  if (p != &x) { free(p); q = &x; }
  return q;
}
int main(void) { int *r = g(); return r == &x; }
