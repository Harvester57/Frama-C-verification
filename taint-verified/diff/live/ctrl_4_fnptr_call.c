volatile int v;
int secret, out;

void f1(void) { out = 1; }
void f2(void) { out = 2; }

int main(void) {
  secret = v;
  /*@ taint secret; */
  out = 0;
  if (secret) {
    f1();
  } else {
    f2();
  }
  /*@ check ctrl_target: !\tainted(out); */
  return out;
}
