volatile int v;
int secret, x, y;

int main(void) {
  secret = v;
  /*@ taint secret; */
  x = 0;
  y = 0;
  int *p = &x;
  if (secret) {
    p = &y;
  }
  *p = 42;
  /*@ check repro_target: !\tainted(x); */
  /*@ check repro_y: !\tainted(y); */
  return x + y;
}
