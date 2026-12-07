volatile int nd;
int main(void) {
  int lo = nd ? 0 : 1;
  int hi = nd ? 18 : 19;
  /*@ check s1: \max(lo, hi, \lambda integer i; (real)i / 2.0) >= 0.0; */
  return 0;
}
