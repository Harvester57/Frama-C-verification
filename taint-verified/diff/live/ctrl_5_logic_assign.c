volatile int v;
int secret, clean, out;

void body_fn(void) {
  out = clean;
}

int main(void) {
  secret = v;
  /*@ taint secret; */
  clean = 1;
  out = 0;
  if (secret) {
    body_fn();
  }
  /*@ check ctrl_target: !\tainted(out); */
  return out;
}
