/* #198 witness 2: dangling copy after block-scope exit */
volatile int nd;
int x;
int main(void) {
  int *p, *q;
  {
    int y = 1;
    p = nd ? &y : &x;
    q = p;
  }
  int *r = q;            /* UB when q == &y (lifetime of y ended) */
  return (r == p);
}
