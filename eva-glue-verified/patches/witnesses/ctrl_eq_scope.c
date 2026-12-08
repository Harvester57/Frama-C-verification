/* control: reads happen while y is still alive */
volatile int nd;
int x;
int main(void) {
  int *p, *q;
  int ok;
  {
    int y = 1;
    p = nd ? &y : &x;
    q = p;
    int *r = q;
    ok = (r == p);
  }
  return ok;
}
