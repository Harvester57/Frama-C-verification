/* Live candidate N1 (silent Bottom): both pointed locals die at the end of
   the block, so q is always dangling at the read. UB on every execution:
   a sound analysis must flag the read of *q (or the use of q). */
volatile int nd;
int *p, *q, r;
int main(void) {
  {
    int y = 1, z = 2;
    p = nd ? &y : &z;
    q = p;
  }
  r = *q; /* READ */
  return r;
}
