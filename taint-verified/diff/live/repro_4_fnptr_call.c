volatile int v;
int secret, out;
void (*fp)(void);

void f1(void) { out = 1; }
void f2(void) { out = 2; }

int main(void) {
  secret = v;
  /*@ taint secret; */
  fp = secret ? f1 : f2;
  out = 0;
  fp();
  /*@ check repro_target: !\tainted(out); */
  return out;
}
