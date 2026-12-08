/* #198 variant: equality between globals survives the callee's scope exit */
int *gp, *gq;
volatile int nd;
int x;
void f(void) { int y = 1; gp = nd ? &y : &x; gq = gp; }
int main(void) {
  f();
  int *r = gq;           /* UB when gq == &y (y dead after f returns) */
  return r == &x;
}
