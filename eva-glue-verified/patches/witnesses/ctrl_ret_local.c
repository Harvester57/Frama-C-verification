/* control: y has static storage, so gq never dangles */
int *gp, *gq;
volatile int nd;
int x;
void f(void) { static int y = 1; gp = nd ? &y : &x; gq = gp; }
int main(void) {
  f();
  int *r = gq;
  return r == &x;
}
