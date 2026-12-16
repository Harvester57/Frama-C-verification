volatile int v;
int secret, out;

int main(void) {
  secret = v;
  /*@ taint secret; */
  out = 0;
  if (secret) {
    out = 1;
  }
  /*@ check ctrl_target: !\tainted(out); */
  return out;
}
