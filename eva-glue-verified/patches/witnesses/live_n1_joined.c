/* Live candidate N1, joined variant: q is &y (dies) or &g (global). UB when
   nd != 0 at the assignment. */
volatile int nd;
int g = 7;
int *p, *q, r;
int main(void) {
  {
    int y = 1;
    p = nd ? &y : &g;
    q = p;
  }
  r = *q; /* READ */
  return r;
}
