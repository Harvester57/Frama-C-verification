volatile int v;
int secret;
int out;

void leaf(int n) {
  (void)n;
}

void nonrec(int n) {
  int loc = 0;
  if (n > 0) {
    loc = secret;
    leaf(n - 1);
    out = loc;
  }
}

int main(void) {
  secret = v;
  /*@ taint secret; */
  nonrec(1);
  /*@ check ctrl_target: !\tainted(out); */
  return out;
}
