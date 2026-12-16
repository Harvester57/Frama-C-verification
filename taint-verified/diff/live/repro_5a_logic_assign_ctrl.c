volatile int v;
int secret, clean, out;

/*@ assigns out \from clean; */
void spec_fn(void);

int main(void) {
  secret = v;
  /*@ taint secret; */
  clean = 1;
  out = 0;
  if (secret) {
    spec_fn();
  }
  /*@ check repro_target: !\tainted(out); */
  return out;
}
