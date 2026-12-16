volatile int v;
int g, h, x;

void f(void) {
  /*@ taint g; */
  x = 1;
}

int main(void) {
  h = v;
  /*@ taint h; */
  g = v;
  f();
  /*@ check repro_call1: !\tainted(g); */
  g = 0;
  g = v;
  f();
  /*@ check repro_target: !\tainted(g); */
  return g;
}
